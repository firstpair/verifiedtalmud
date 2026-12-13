import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 78b:14. The anonymous exposition links moral accounting with establishment in this world and the next.
MODEL: Take the promise in one direction only and distinguish its two consequences.
-/
namespace Talmud.AccountingTwoWorlds
open Catalog

def test (a b c : Prop) := a → b ∧ c

theorem criterion (a b c : Prop) (h : test a b c) (k : ¬b ∨ ¬c) :
    ¬a := by
  simp [test] at * <;> grind

theorem boundary (b c : Prop) :
    test True b c ∧ test False b c ↔ b ∧ c := by
  simp [test] at * <;> grind

end Talmud.AccountingTwoWorlds
