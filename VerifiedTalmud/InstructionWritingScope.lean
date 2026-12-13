import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 15b:23-24. Rava attributes to Rabbi Yehuda a contrast between writing the curses alone and including instructions under the broader writing command.
MODEL: Count prescribed core passages and instructions separately, assuming no extra text. Compare completeness under the two formulations.
-/
namespace Talmud.InstructionWritingScope
open Catalog

def test (v : Person) (authority : Person) (core commands written : Nat) (broad : Prop) := v=«rava» ∧ authority=«rabbi-yehudah-b-ilai» ∧ (broad ∧ written=core+commands ∨ ¬broad ∧ written=core)

theorem criterion (c i x y : Nat) (h : test «rava» «rabbi-yehudah-b-ilai» c i x True) (k : test «rava» «rabbi-yehudah-b-ilai» c i y False) :
    x-y=i ∧ (x=y ↔ i=0) := by
  simp [test,«rava»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem boundary (c i x k : Nat) (h : test «rava» «rabbi-yehudah-b-ilai» c i x False) :
    test «rava» «rabbi-yehudah-b-ilai» c i (x+k) True ↔ k=i := by
  simp [test,«rava»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.InstructionWritingScope
