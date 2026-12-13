import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 66b:8-10. Rabbi Yoshiah requires matched eligibility while Rabbi Yonatan cites a case of independent liability.
MODEL: Compare only the disputed matching condition with all other prerequisites fixed. The two flags describe each party’s independent eligibility.
-/
namespace Talmud.JointLiabilityCondition
open Catalog

def test (v : Person) (a b : Prop) := v=«rabbi-yoshiah» ∧ a ∧ b ∨ v=«rabbi-yonatan» ∧ a

theorem criterion (a b : Prop) :
    test «rabbi-yonatan» a b ∧ ¬test «rabbi-yoshiah» a b ↔ a ∧ ¬b := by
  simp [test,«rabbi-yoshiah»,«rabbi-yonatan»] at * <;> grind

theorem boundary (a b : Prop) :
    test «rabbi-yoshiah» a b ↔ test «rabbi-yonatan» a b ∧ test «rabbi-yonatan» b a := by
  simp [test,«rabbi-yoshiah»,«rabbi-yonatan»] at * <;> grind

end Talmud.JointLiabilityCondition
