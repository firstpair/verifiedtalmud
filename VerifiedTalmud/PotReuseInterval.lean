import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 3:1:12. Rav’s report contrasts another kind after three dishes with the same kind after Passover.
MODEL: Test the distinction during the festival and after it, holding other conditions fixed.
-/
namespace Talmud.PotReuseInterval
open Catalog

def test (v : Person) (same over : Prop) (dishes : Nat) := v=«rav» ∧ (over ∨ ¬same ∧ 3≤dishes)

theorem criterion (o : Prop) (d : Nat) :
    test «rav» False o d ∧ ¬test «rav» True o d ↔ ¬o ∧ 3≤d := by
  simp [test] at * <;> grind

theorem boundary (s k : Prop) (d : Nat) :
    ¬test «rav» s k d ∧ test «rav» s k (d+1) ↔ ¬s ∧ ¬k ∧ d=2 := by
  simp [test] at * <;> grind

end Talmud.PotReuseInterval
