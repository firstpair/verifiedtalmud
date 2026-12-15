import VerifiedTalmud.Catalog
/-! 42b:21. Check that Rabbi Zeira opens the question and Rabba’s view closes it. The final token introduces partitions. Avoid attributing a complete ruling on the boat’s sides to this fragment. -/
namespace Talmud.ZeirasQuestionAboutRabbasExplanation
open Catalog

def words : List String := ["ורבי", "זירא", "מאי", "טעמא", "לא", "אמר", "כרבה", "אמר", "לך", "מחיצות"]

abbrev disagreement := words.take 7
abbrev response := words.drop 7

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 0).take 2 = ["ורבי", "זירא"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 6).take 1 = ["כרבה"]) else
  false

theorem textualCase  :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 0).take 7 = ["ורבי", "זירא", "מאי", "טעמא", "לא", "אמר", "כרבה"]) ∧
    (disagreement.take 2 = ["ורבי","זירא"] ∧ disagreement.getLast? = some "כרבה") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 7).take 3 = ["אמר", "לך", "מחיצות"]) ∧
    (response = ["אמר","לך","מחיצות"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ZeirasQuestionAboutRabbasExplanation
