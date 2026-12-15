import VerifiedTalmud.Catalog
/-! 77a:14. Take the shared altar unfitness asserted by the question as input to any rule using that fact alone. The aligned objection contrasts the two outcomes. Leave the additional distinguishing ground unspecified. -/
namespace Talmud.UnfitnessAloneCannotSeparateTheCases
open Catalog

def words : List String := ["ורבי", "אליעזר", "מאי", "שנא", "רובע", "ונרבע", "דלא", "חזו", "בעלת", "מום", "נמי", "לא", "חזי"]

abbrev sameTest (rule : Bool → Bool) (first second : Bool) := rule first = rule second

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 0).take 2 = ["ורבי", "אליעזר"]) else
  false

theorem textualCase (rule : Bool → Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 0).take 4 = ["ורבי", "אליעזר", "מאי", "שנא"] ∧
     (words.drop 6).take 7 = ["דלא", "חזו", "בעלת", "מום", "נמי", "לא", "חזי"]) ∧
    (sameTest rule false false) := by
  refine ⟨by decide, ?_⟩
  rfl

theorem consequence (a b : Bool) (h : a ≠ b) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 8).take 5 = ["בעלת", "מום", "נמי", "לא", "חזי"]) ∧
    (¬ ∃ rule : Bool → Bool, rule false = a ∧ rule false = b) := by
  refine ⟨by decide, ?_⟩
  intro e; obtain ⟨_, x, y⟩ := e; exact h (x.symm.trans y)

end Talmud.UnfitnessAloneCannotSeparateTheCases
