/*
 * The C ABI of the tlxmss signing steps (src/ffi.rs, src/steps.rs). Hand-written: keep it in step with src/ffi.rs.
 *
 * Link the static library of `cargo build --release` (target/release/libtlxmss.a) with -lm -ldl -lpthread.
 *
 * Each function but tlxmss_signer_free and tlxmss_verify returns TLXMSS_OK or an error code, and writes the error
 * text, NUL-terminated and cut to fit, to `err` of `err_len` bytes if `err` is not null. A handle is safe to use from
 * several threads at once.
 *
 * The flow of a signing at `leaf` of the 32-byte `root` with a quorum J of t operators:
 *   round 1: each member of J sends tlxmss_round1_share(leaf, J, context); release it only once `root` is fixed at
 *            `leaf`, under a context that names the step of the agreement that releases it;
 *   rho     = tlxmss_combine_round1(leaf, J, the parts in the order of J), checked against the commitment c_e;
 *   round 2: each member of J sends tlxmss_round2_shares(leaf, root, J, rho), which first records root at leaf;
 *   sig     = tlxmss_combine_round2(leaf, root, J, rho, the parts in the order of J), 1,556 bytes, verified.
 */
#ifndef TLXMSS_H
#define TLXMSS_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

#define TLXMSS_OK 0
#define TLXMSS_INVALID 1 /* a null pointer or a malformed argument */
#define TLXMSS_REFUSED 2 /* a leaf with no key or with another root, a quorum without this operator */
#define TLXMSS_FAILED 3  /* a value that does not match its commitment, a signature that does not verify */
#define TLXMSS_LOAD 4    /* the keystore or the cache does not load */
#define TLXMSS_BUFFER 5  /* the output buffer is too small */
#define TLXMSS_PANIC 6   /* a panic in the library, as an I/O error on the records */

#define TLXMSS_SIGNATURE_SIZE 1556
#define TLXMSS_ROUND2_MAX 1024 /* 16 bytes for each of at most 64 chains */

typedef struct TlxmssSigner TlxmssSigner;

int tlxmss_signer_open(const char *keystore, const char *password, const char *cache, const char *records,
                       TlxmssSigner **out, char *err, size_t err_len);

void tlxmss_signer_free(TlxmssSigner *signer);

int tlxmss_signer_info(const TlxmssSigner *signer, uint32_t *id, uint32_t *threshold, uint32_t *operators,
                       uint32_t *leaves, uint8_t public_key[32], char *err, size_t err_len);

int tlxmss_round1_share(const TlxmssSigner *signer, uint32_t leaf, const uint32_t *quorum, size_t quorum_len,
                        const uint8_t context[32], uint8_t share[16], char *err, size_t err_len);

/* `shares` holds 16 bytes for each quorum member, in the order of `quorum`. */
int tlxmss_combine_round1(const TlxmssSigner *signer, uint32_t leaf, const uint32_t *quorum, size_t quorum_len,
                          const uint8_t *shares, uint8_t rho[16], char *err, size_t err_len);

int tlxmss_round2_shares(const TlxmssSigner *signer, uint32_t leaf, const uint8_t root[32], const uint32_t *quorum,
                         size_t quorum_len, const uint8_t rho[16], uint8_t *share, size_t share_cap,
                         size_t *share_len, char *err, size_t err_len);

/* `shares` holds `share_len` bytes for each quorum member, in the order of `quorum`. */
int tlxmss_combine_round2(const TlxmssSigner *signer, uint32_t leaf, const uint8_t root[32], const uint32_t *quorum,
                          size_t quorum_len, const uint8_t rho[16], const uint8_t *shares, size_t share_len,
                          uint8_t signature[TLXMSS_SIGNATURE_SIZE], char *err, size_t err_len);

/* 1 if the signature passes the leanVM verifier, else 0. */
int tlxmss_verify(const uint8_t public_key[32], const uint8_t message[32], const uint8_t *signature,
                  size_t signature_len);

#ifdef __cplusplus
}
#endif

#endif
