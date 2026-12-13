import VerifiedTalmud.Catalog

/-!
SOURCE: Arakhin 29a:15-16. The baraita makes Jubilee observance necessary for each of three institutions.
MODEL: Represent only these implications and avoid assuming that Jubilee observance is sufficient.
-/
namespace Talmud.JubileeNecessaryConditions
open Catalog

def test (j a b c : Prop) := (a → j) ∧ (b → j) ∧ (c → j)

theorem criterion (j a b c : Prop) (h : test j a b c) (k : a ∨ b ∨ c) :
    j := by
  simp [test] at * <;> grind

theorem boundary (a b c : Prop) :
    test True a b c ∧ ¬test False a b c ↔ a ∨ b ∨ c := by
  simp [test] at * <;> grind

end Talmud.JubileeNecessaryConditions
