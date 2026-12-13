import VerifiedTalmud.Catalog

namespace Talmud.EntrustedFunds
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 6:7:1–2.
MODELING: The adult dispute in the Mishnah only, with Yose’s sale argument as a separate premise. Restrict to settings where an instruction to the trustee is disputed. The following distinctions about establishment of the trust are not reduced to a single timing rule. -/

def redirect (p : Person) (adult : Prop) :=
  p = «rabbi-yose-b-chalafta» ∧ adult
def eventual (p : Person) (adult sell : Prop) :=
  redirect p adult ∨ adult ∧ sell

theorem immediate (a : Prop) :
    (redirect «rabbi-yose-b-chalafta» a ∧ ¬ redirect «rabbi-meir» a) ↔ a := by
  have n : «rabbi-meir» ≠ «rabbi-yose-b-chalafta» := by decide
  simp [redirect,n]

theorem difference (a s : Prop) :
    (eventual «rabbi-yose-b-chalafta» a s ∧ ¬ eventual «rabbi-meir» a s) ↔ a ∧ ¬ s := by
  have n : «rabbi-meir» ≠ «rabbi-yose-b-chalafta» := by decide
  simp [eventual,redirect,n]
  <;> grind

theorem sameOutcome :
    eventual «rabbi-yose-b-chalafta» True True ∧ eventual «rabbi-meir» True True ∧
    ¬ (redirect «rabbi-yose-b-chalafta» True ↔ redirect «rabbi-meir» True) := by
  have n : «rabbi-meir» ≠ «rabbi-yose-b-chalafta» := by decide
  simp [eventual,redirect,n]

end Talmud.EntrustedFunds
