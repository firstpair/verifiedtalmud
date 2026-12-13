import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nazir 4:4:7. Rav Hisda’s disposition of leftover nazir bread is explained by eliminating independent use and transfer.
MODEL: Assume the two listed uses and leaving the bread exhaust the possibilities. No independent ritual conclusion.
-/
namespace Talmud.LeftoverBreadExhaustion
open Catalog

def test (v : Person) (a i l : Prop) := v=«rav-chisda» ∧ (a ∨ i ∨ l)

theorem criterion (a i l : Prop) (h : test «rav-chisda» a i l) (q : ¬a ∧ ¬i) :
    l := by
  simp [test] at * <;> grind

theorem boundary (a i : Prop) :
    test «rav-chisda» a i True ∧ ¬test «rav-chisda» a i False ↔ ¬a ∧ ¬i := by
  simp [test] at * <;> grind

end Talmud.LeftoverBreadExhaustion
