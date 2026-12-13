import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 13a:10-11. The answer distinguishes monetary acquisition of land from exchange using a utensil worth less than a peruta.
MODEL: Test the monetary minimum only, with a qualifying exchange token as an alternative for land. Leave the identities of Rabbi Yaakov, Asi and Mani undetermined.
-/
namespace Talmud.LandTokenExchange
open Catalog

def test (l e : Prop) (v p : Nat) := p≤v ∨ l ∧ e

theorem criterion (l e : Prop) (v p : Nat) :
    test l e v p ∧ ¬test False e v p ↔ l ∧ e ∧ v<p := by
  simp [test] at * <;> grind

theorem boundary (v p q : Nat) (h : v<p) :
    (test True False (v+q) p ↔ 0<p-v ∧ p-v≤q) ∧ test True True v p := by
  simp [test] at * <;> grind

end Talmud.LandTokenExchange
