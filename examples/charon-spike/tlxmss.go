// Copyright © 2026 Obol Labs Inc. SPDX-License-Identifier: MIT OR Apache-2.0

//go:build pqspike

package pqspike

/*
#cgo CFLAGS: -I${SRCDIR}/../../include
#cgo LDFLAGS: -L${SRCDIR}/../../target/release -l:libtlxmss.a -lm -ldl -lpthread
#include <stdlib.h>
#include "tlxmss.h"
*/
import "C"

import (
	"time"
	"unsafe"

	"github.com/obolnetwork/charon/app/errors"
)

// The sizes of include/tlxmss.h: a leanXMSS signature, public key and signed root, a PRAWNS value (a round-1 share,
// rho) and a round-1 context.
const (
	SignatureSize = C.TLXMSS_SIGNATURE_SIZE
	PublicKeySize = C.TLXMSS_PUBLIC_KEY_SIZE
	RootSize      = C.TLXMSS_MESSAGE_SIZE
	ValueSize     = C.TLXMSS_VALUE_SIZE
	ContextSize   = C.TLXMSS_CONTEXT_SIZE
)

const errLen = 512

// Error codes of include/tlxmss.h.
const (
	codeInvalid = C.TLXMSS_INVALID
	codeRefused = C.TLXMSS_REFUSED
	codeFailed  = C.TLXMSS_FAILED
	codeLoad    = C.TLXMSS_LOAD
	codeBuffer  = C.TLXMSS_BUFFER
	codePanic   = C.TLXMSS_PANIC
)

// ErrRefused is wrapped by errors of requests that the signer refuses: a leaf with no key or with another root, or a
// quorum without this operator.
var ErrRefused = errors.NewSentinel("tlxmss refused")

// cgoTime accumulates the wall time spent in the Rust steps, for the CPU-cost report of the latency test.
var cgoTime = newDurationCounter()

func ffiError(code C.int, buf []byte) error {
	n := 0
	for n < len(buf) && buf[n] != 0 {
		n++
	}

	msg := string(buf[:n])
	switch code {
	case codeRefused:
		return errors.Wrap(ErrRefused, msg)
	case codeInvalid:
		return errors.New("tlxmss invalid argument: " + msg)
	case codeFailed:
		return errors.New("tlxmss failed: " + msg)
	case codeLoad:
		return errors.New("tlxmss load: " + msg)
	case codeBuffer:
		return errors.New("tlxmss buffer: " + msg)
	case codePanic:
		return errors.New("tlxmss panic: " + msg)
	default:
		return errors.New("tlxmss unknown error: " + msg)
	}
}

// Signer is a handle on one operator's threshold leanXMSS key share and its leaf records.
type Signer struct {
	h         *C.TlxmssSigner
	ID        int
	Threshold int
	Operators int
	Leaves    int
	PublicKey [PublicKeySize]byte
}

// Open modes of the leaf records, as include/tlxmss.h defines them.
const (
	OpenProvision = C.TLXMSS_OPEN_PROVISION
	OpenResume    = C.TLXMSS_OPEN_RESUME
	OpenRecover   = C.TLXMSS_OPEN_RECOVER
)

// OpenSigner loads a keystore with its public cache; records is the directory of the operator's leaf records, opened
// in mode (OpenProvision, OpenResume or OpenRecover). The library reads password during the call only; the caller
// wipes it.
func OpenSigner(keystore string, password []byte, cache, records string, mode uint32) (*Signer, error) {
	cs := []*C.char{C.CString(keystore), C.CString(cache), C.CString(records)}
	defer func() {
		for _, c := range cs {
			C.free(unsafe.Pointer(c))
		}
	}()

	var (
		h   *C.TlxmssSigner
		buf = make([]byte, errLen)
		pw  *C.uint8_t
	)

	if len(password) > 0 {
		pw = (*C.uint8_t)(unsafe.Pointer(&password[0]))
	}

	if code := C.tlxmss_signer_open(cs[0], pw, C.size_t(len(password)), cs[1], cs[2], C.uint32_t(mode), &h, cbuf(buf), errLen); code != 0 {
		return nil, ffiError(code, buf)
	}

	var id, t, n, leaves C.uint32_t

	s := &Signer{h: h}
	if code := C.tlxmss_signer_info(h, &id, &t, &n, &leaves, (*C.uint8_t)(&s.PublicKey[0]), cbuf(buf), errLen); code != 0 {
		C.tlxmss_signer_free(h)
		return nil, ffiError(code, buf)
	}

	s.ID, s.Threshold, s.Operators, s.Leaves = int(id), int(t), int(n), int(leaves)

	return s, nil
}

// Close frees the handle.
func (s *Signer) Close() {
	C.tlxmss_signer_free(s.h)
	s.h = nil
}

// Round1Share returns this operator's 18-byte round-1 share of rho at leaf for quorum, masked under context.
func (s *Signer) Round1Share(leaf uint32, quorum []int, context [ContextSize]byte) ([ValueSize]byte, error) {
	defer cgoTime.since(time.Now())

	var (
		share [ValueSize]byte
		buf   = make([]byte, errLen)
		q     = cquorum(quorum)
	)

	code := C.tlxmss_round1_share(s.h, C.uint32_t(leaf), qptr(q), C.size_t(len(q)),
		(*C.uint8_t)(&context[0]), (*C.uint8_t)(&share[0]), cbuf(buf), errLen)
	if code != 0 {
		return share, ffiError(code, buf)
	}

	return share, nil
}

// CombineRound1 returns rho from the quorum's round-1 shares, in quorum order, checked against the commitment c_e.
func (s *Signer) CombineRound1(leaf uint32, quorum []int, shares [][ValueSize]byte) ([ValueSize]byte, error) {
	defer cgoTime.since(time.Now())

	var (
		rho  [ValueSize]byte
		buf  = make([]byte, errLen)
		q    = cquorum(quorum)
		flat = make([]byte, 0, ValueSize*len(shares))
	)

	for _, share := range shares {
		flat = append(flat, share[:]...)
	}

	if len(flat) == 0 {
		return rho, errors.New("no shares")
	}

	code := C.tlxmss_combine_round1(s.h, C.uint32_t(leaf), qptr(q), C.size_t(len(q)),
		(*C.uint8_t)(&flat[0]), (*C.uint8_t)(&rho[0]), cbuf(buf), errLen)
	if code != 0 {
		return rho, ffiError(code, buf)
	}

	return rho, nil
}

// Round2Shares returns this operator's round-2 share for root at leaf in quorum. It durably records (leaf, root)
// first and refuses another root at a used leaf.
func (s *Signer) Round2Shares(leaf uint32, root [RootSize]byte, quorum []int, rho [ValueSize]byte) ([]byte, error) {
	defer cgoTime.since(time.Now())

	var (
		out    = make([]byte, C.TLXMSS_ROUND2_MAX)
		outLen C.size_t
		buf    = make([]byte, errLen)
		q      = cquorum(quorum)
	)

	code := C.tlxmss_round2_shares(s.h, C.uint32_t(leaf), (*C.uint8_t)(&root[0]), qptr(q), C.size_t(len(q)),
		(*C.uint8_t)(&rho[0]), (*C.uint8_t)(&out[0]), C.size_t(len(out)), &outLen, cbuf(buf), errLen)
	if code != 0 {
		return nil, ffiError(code, buf)
	}

	return out[:outLen], nil
}

// CombineRound2 returns the verified 1,894-byte signature of root at leaf from the quorum's round-2 shares, in
// quorum order.
func (s *Signer) CombineRound2(leaf uint32, root [RootSize]byte, quorum []int, rho [ValueSize]byte, shares [][]byte) ([SignatureSize]byte, error) {
	defer cgoTime.since(time.Now())

	var (
		sig  [SignatureSize]byte
		buf  = make([]byte, errLen)
		q    = cquorum(quorum)
		flat []byte
	)

	if len(shares) != len(quorum) {
		return sig, errors.New("one share per quorum member")
	}

	shareLen := len(shares[0])
	for _, share := range shares {
		if len(share) != shareLen {
			return sig, errors.New("shares of different lengths")
		}

		flat = append(flat, share...)
	}

	var sharesPtr *C.uint8_t
	if len(flat) > 0 {
		sharesPtr = (*C.uint8_t)(&flat[0])
	}

	code := C.tlxmss_combine_round2(s.h, C.uint32_t(leaf), (*C.uint8_t)(&root[0]), qptr(q), C.size_t(len(q)),
		(*C.uint8_t)(&rho[0]), sharesPtr, C.size_t(shareLen), (*C.uint8_t)(&sig[0]), cbuf(buf), errLen)
	if code != 0 {
		return sig, ffiError(code, buf)
	}

	return sig, nil
}

// Verify checks a signature with the unmodified leanVM verifier.
func Verify(pubkey [PublicKeySize]byte, msg [RootSize]byte, sig []byte) bool {
	if len(sig) == 0 {
		return false
	}

	return C.tlxmss_verify((*C.uint8_t)(&pubkey[0]), (*C.uint8_t)(&msg[0]), (*C.uint8_t)(&sig[0]), C.size_t(len(sig))) == 1
}

func cquorum(quorum []int) []C.uint32_t {
	q := make([]C.uint32_t, len(quorum))
	for i, j := range quorum {
		q[i] = C.uint32_t(j)
	}

	return q
}

// qptr is the C pointer of a quorum; the C side rejects an empty quorum, so a nil pointer is fine there.
func qptr(q []C.uint32_t) *C.uint32_t {
	return unsafe.SliceData(q)
}

func cbuf(buf []byte) *C.char {
	return (*C.char)(unsafe.Pointer(&buf[0]))
}
