import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 62b:24. Yose bar Yehuda argues from sackcloth at a royal gate to greater disrespect in a higher presence.
MODEL: Assume exclusion extends upward in both dignity and offensiveness. Test only this proposed double comparison.
-/
namespace Talmud.DoubleDecorum
open Catalog

def test (v : Person) (rank offense higher worse : Nat) := v=«rabbi-yose-b-yehudah» ∧ rank≤higher ∧ offense≤worse

theorem criterion (a b c d e f : Nat) (h : test «rabbi-yose-b-yehudah» a b c d) (k : test «rabbi-yose-b-yehudah» c d e f) :
    test «rabbi-yose-b-yehudah» a b e f := by
  simp [test] at * <;> grind

theorem boundary (a b c d : Nat) (h : test «rabbi-yose-b-yehudah» a b c d) :
    test «rabbi-yose-b-yehudah» c d a b ↔ a=c ∧ b=d := by
  simp [test] at * <;> grind

end Talmud.DoubleDecorum
