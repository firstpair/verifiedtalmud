import VerifiedTalmud.Catalog
/-! 17a:4–5. The flags mark a final verdict (“go and give him”) and witnesses who say he did not repay. After a final verdict, with such witnesses, he is presumed a denier. The flags are as before. Before the verdict is final he was only evading, thinking the judges would reconsider, so he is not presumed a denier. -/
namespace Talmud.DenierAfterTheFinalVerdict
open Catalog

def paragraph4 : List String := ["אלא", "אי", "איכא", "לפלוגי", "הכי", "הוא", "דאיכא", "לפלוגי", "אמרו", "לו", "צא", "תן", "לו", "ואמר", "פרעתי", "והעדים", "מעידין", "אותו", "שלא", "פרעו", "(וחזר", "ואמר", "פרעתי)", "הוחזק", "כפרן", "לאותו", "ממון"]
def paragraph5 : List String := ["חייב", "אתה", "ליתן", "לו", "ואמר", "פרעתי", "והעדים", "מעידין", "אותו", "שלא", "פרע", "וחזר", "ואמר", "פרעתי", "לא", "הוחזק", "כפרן", "לאותו", "ממון"]

def words : List String := paragraph4 ++ paragraph5
abbrev presumedDenier (verdictFinal witnessesAgainst : Bool) : Bool := verdictFinal && witnessesAgainst

theorem textualCase  :
    ((words.drop 8).take 7 = ["אמרו", "לו", "צא", "תן", "לו", "ואמר", "פרעתי"]) ∧
    (presumedDenier true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Bool) :
    ((words.drop 27).take 6 = ["חייב", "אתה", "ליתן", "לו", "ואמר", "פרעתי"]) ∧
    (presumedDenier false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.DenierAfterTheFinalVerdict
