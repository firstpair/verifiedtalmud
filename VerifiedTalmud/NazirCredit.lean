import VerifiedTalmud.Catalog

namespace Talmud.NazirCredit
open Catalog

/- SOURCE: Nazir 46b:10–12.
MODELING: Count the three required offerings after a peace offering made with an incorrect designation and correctly designated remaining offerings. Distinguish credit from the validity of shaving. -/

def credit (p : Person) (other remaining : Nat) :=
  p = «shimon-bar-yochai» ∧ other ≤ 2 ∧ remaining + other = 3

theorem outstanding (k r : Nat) (h : credit «shimon-bar-yochai» k r) :
    1 ≤ r ∧ (r = 1 ↔ k = 2) ∧ (r < 3 ↔ 0 < k) := by
  unfold credit at h
  omega

theorem strictGain (k r l s : Nat) (a : credit «shimon-bar-yochai» k r)
    (b : credit «shimon-bar-yochai» l s) : k < l ↔ s < r := by
  unfold credit at *
  omega

end Talmud.NazirCredit
