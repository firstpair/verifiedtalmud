import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shekalim 5:4:9. Ḥama’s praise of synagogue investment at Lod elicits the objection that funds could support learners.
MODEL: Test the opportunity cost of that investment with an illustrative fixed support requirement. No sums are reported.
-/
namespace Talmud.LodInvestmentAlternative
open Catalog

def test (v : Person) (fund building support : Nat) := v=«rabbi-hama-b-r-hanina» ∧ building≤fund ∧ support≤fund ∧ fund<building+support

theorem criterion (f b s : Nat) (_h : test «rabbi-hama-b-r-hanina» f b s) :
    0<b ∧ 0<s ∧ f-b<s := by
  simp [test] at * <;> grind

theorem boundary (f b s k : Nat) (_h : test «rabbi-hama-b-r-hanina» f b s) :
    ¬test «rabbi-hama-b-r-hanina» (f+k) b s ↔ b+s-f≤k := by
  simp [test] at * <;> grind

end Talmud.LodInvestmentAlternative
