import VerifiedTalmud.Catalog

namespace Talmud.SignatureHearing
open Catalog

/- SOURCE: Ketubot 21b:4–5.
MODELING: The deductions from authentication. Count distinct judges knowing the signatures and those otherwise reached by testimony. Require separate coverage of each. -/

def complete (judges : Nat) (recognize : Nat) (hear : Nat) := recognize+hear=judges

theorem twoRecognizers (judges : Nat) (recognize : Nat) (hear : Nat) : judges=3 → recognize=2 → (complete judges recognize hear ↔ hear=1) := by
  unfold complete at *
  grind

theorem noRepeatedSubstitutions (judges : Nat) (recognize : Nat) (hear : Nat) : recognize+2≤judges → hear≤1 → ¬complete judges recognize hear := by
  unfold complete at *
  grind

end Talmud.SignatureHearing
