import VerifiedTalmud.Catalog

namespace Talmud.NurseCommitment
open Catalog
set_option autoImplicit false

def exceptional (p : Person) (n c : Prop) := p=«rav-nachman-b-yaakov» ∧ (n ∧ c)

theorem gap (n c : Prop) : (n ∧ ¬ exceptional «rav-nachman-b-yaakov» n c) ↔ n ∧ ¬c := by
  unfold exceptional at *
  grind

theorem difference (n a b : Prop) : (exceptional «rav-nachman-b-yaakov» n a ∧ ¬ exceptional «rav-nachman-b-yaakov» n b) ↔ n ∧ a ∧ ¬b := by
  unfold exceptional at *
  grind

end Talmud.NurseCommitment
