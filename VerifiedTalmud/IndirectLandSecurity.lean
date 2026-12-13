import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sheviit 10:2:6. The prozbol example reaches Levi’s land through Reuben’s outstanding debt.
MODEL: The names are illustrative parties. Encode the first debt, direct land, onward debt and onward land in this two-link example.
-/
namespace Talmud.IndirectLandSecurity
open Catalog

def test (a b c d : Prop) := a ∧ (b ∨ c ∧ d)

theorem criterion (a b c d : Prop) :
    test a b c d ∧ ¬test a b False d ↔ a ∧ ¬b ∧ c ∧ d := by
  simp [test] at * <;> grind

theorem boundary (a c d : Prop) :
    test a False c d ↔ test a (c ∧ d) False False := by
  simp [test] at * <;> grind

end Talmud.IndirectLandSecurity
