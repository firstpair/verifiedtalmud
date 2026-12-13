import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 72b:16-17. Rabbi Yohanan and Resh Lakish differ over the eleventh day guarding the tenth.
MODEL: Test following-day observance inside the eleven-day block. Distinguish serving the preceding day from requiring its own guard.
-/
namespace Talmud.EleventhGuardBoundary
open Catalog

def test (v : Person) (d g : Nat) := 1≤d ∧ g=d+1 ∧ (v=«rabbi-yochanan-b-napacha» ∧ g≤11 ∨ v=«rabbi-shimon-b-lakish» ∧ g<11)

theorem criterion (d g : Nat) :
    test «rabbi-yochanan-b-napacha» d g ∧ ¬test «rabbi-shimon-b-lakish» d g ↔ d=10 ∧ g=11 := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

theorem boundary (d g : Nat) (h : test «rabbi-yochanan-b-napacha» d g) :
    test «rabbi-shimon-b-lakish» d g ↔ test «rabbi-yochanan-b-napacha» g (g+1) := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

end Talmud.EleventhGuardBoundary
