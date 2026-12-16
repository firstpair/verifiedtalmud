import VerifiedTalmud.Catalog
/-! 9b:14. Use the preceding distances of two and four handbreadths. Only one gap is strictly under three, which motivates the question. Compare the proposal with the two-sided requirement in the answer on 10a. The tests differ precisely when the gaps straddle the cutoff. -/
namespace Talmud.LavudFromOneDirection
open Catalog

def words : List String := ["ולימא", "לבוד", "מרוח", "אחת", "ותשתרי"]

abbrev one165 (a b : Nat) := a < 3 ∨ b < 3
abbrev both165 (a b : Nat) := a < 3 ∧ b < 3

theorem textualCase  :
    ((words.drop 0).take 5 = ["ולימא", "לבוד", "מרוח", "אחת", "ותשתרי"]) ∧
    (one165 2 4 ∧ ¬ both165 2 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Nat) :
    ((words.drop 1).take 4 = ["לבוד", "מרוח", "אחת", "ותשתרי"]) ∧
    ((one165 a b ∧ ¬ both165 a b) ↔ (a < 3 ∧ 3 ≤ b) ∨ (b < 3 ∧ 3 ≤ a)) := by
  refine ⟨by decide, ?_⟩
  unfold one165 both165
  omega

end Talmud.LavudFromOneDirection
