import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Chagigah 2:1:17. Yoḥanan reports the Sages’ distinction between heavenly priority in creation and earthly priority in completion.
MODEL: Use strict order between starts and between finishes, allowing zero duration.
-/
namespace Talmud.CreationReversedFinish
open Catalog

def test (v : Person) (sky earth skyDuration earthDuration : Nat) := v=«rabbi-yochanan-b-napacha» ∧ sky<earth ∧ earth+earthDuration<sky+skyDuration

theorem criterion (s e a b : Nat) (_h : test «rabbi-yochanan-b-napacha» s e a b) :
    b+2≤a := by
  simp [test] at * <;> grind

theorem boundary (s e a b : Nat) (_h : s<e) :
    test «rabbi-yochanan-b-napacha» s e a b ↔ e-s<a-b := by
  simp [test] at * <;> grind

end Talmud.CreationReversedFinish
