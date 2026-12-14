import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 49a:15-16. Rabbah and Rav Hisda differ on the woman’s compensation claim after her husband’s death.
MODEL: Assume death without heirs before payment. Track who initially acquires the claim for strictly ordered injury and death. Rav Hisda excludes the woman as a successor to this particular right.
-/
namespace Talmud.ConvertClaimTiming
open Catalog

def test (v : Person) (m : Prop) (i d : Nat) := (v=«rabbah-b-nachmani» ∧ (m ∧ d<i ∨ ¬m ∧ i<d)) ∨ (v=«rav-chisda» ∧ ¬m ∧ i<d)

theorem criterion (m : Prop) (i d : Nat) :
    test «rabbah-b-nachmani» m i d ∧ ¬test «rav-chisda» m i d ↔ m ∧ d<i := by
  simp [test,«rabbah-b-nachmani»,«rav-chisda»] at * <;> grind

theorem boundary (i d : Nat) :
    (test «rabbah-b-nachmani» True i d ∨ test «rav-chisda» False i d) ↔ i≠d := by
  simp [test,«rabbah-b-nachmani»,«rav-chisda»] at * <;> grind

end Talmud.ConvertClaimTiming
