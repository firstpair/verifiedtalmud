import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sanhedrin 7:6:6. Rabbi Jeremiah questions transfer of a married-woman charge to a case already covered by a specific kinship charge.
MODEL: Model the proposed inference from ordinary liability and the objection giving precedence to the specific charge. The objection is tested conditionally.
-/
namespace Talmud.CompetingChargeInference
open Catalog

def test (v : Person) (a k x : Prop) := v=«rabbi-yirmeyah» ∧ ((a → x) ∧ (k → ¬x))

theorem criterion (a k : Prop) :
    test «rabbi-yirmeyah» a k True ∨ test «rabbi-yirmeyah» a k False ↔ ¬(a ∧ k) := by
  simp [test] at * <;> grind

theorem boundary (a k : Prop) :
    test «rabbi-yirmeyah» a k True ∧ test «rabbi-yirmeyah» a k False ↔ ¬a ∧ ¬k := by
  simp [test] at * <;> grind

end Talmud.CompetingChargeInference
