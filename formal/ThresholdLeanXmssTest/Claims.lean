module

public import ThresholdLeanXmss.Proofs

/-!
# The two theorems at their claims

Each example applies one theorem at the type of its claim.

So the build of the tests fails if a theorem loses its name or proves another statement.
-/

namespace ThresholdLeanXmss

example (C : Committee) : ThresholdLeanXmssStronglyUnforgeable C := stronglyUnforgeable C

example (C : Committee) : SigningCorrectness C := signingCorrectness C

end ThresholdLeanXmss
