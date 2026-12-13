import VerifiedTalmud.Catalog
/-! 24a:7–8. Index the two proposals by the colleague whose agreement is invoked. Entry into forewarned status under Yose selects the same authority as return under Shimon, and conversely. Given either question, matching Nahman’s answer on it already forces the Yose proposal among the two candidates. Thus it fixes the answer on the other question as well. -/
namespace Talmud.NahmanAndRavaReverseTheTwoAssignments
open Catalog

def paragraph7 : List String := ["אמר", "רב", "נחמן", "אמר", "רב", "אדא", "בר", "אהבה", "הלכה", "כר'", "יהודה", "במועד", "שהרי", "ר'", "יוסי", "מודה", "לו", "והלכה", "כרבי", "מאיר", "בתם", "שהרי", "ר'", "יוסי", "מודה", "לו"]
def paragraph8 : List String := ["אמר", "ליה", "רבא", "לרב", "נחמן", "ולימא", "מר", "הלכה", "כרבי", "מאיר", "במועד", "שהרי", "רבי", "שמעון", "מודה", "לו", "והלכה", "כרבי", "יהודה", "בתם", "שהרי", "רבי", "שמעון", "מודה", "לו", "אמר", "ליה", "אנא", "כרבי", "יוסי", "סבירא", "לי", "דרבי", "יוסי", "נימוקו", "עמו"]

def words : List String := paragraph7 ++ paragraph8
def selected (supporter : Person) (entry : Bool) : Person := if (supporter == «rabbi-yose-b-chalafta») == entry then «rabbi-yehudah-b-ilai» else «rabbi-meir»

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 1).take 2 = ["רב", "נחמן"]) else
  if p = «rava» then decide ((words.drop 28).take 1 = ["רבא"]) else
  if p = «rabbi-meir» then decide ((words.drop 19).take 1 = ["מאיר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 10).take 1 = ["יהודה"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 14).take 1 = ["יוסי"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 39).take 1 = ["שמעון"]) else
  false

theorem textualCase  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 10).take 2 = ["יהודה", "במועד"] ∧
     (words.drop 18).take 3 = ["כרבי", "מאיר", "בתם"] ∧
     (words.drop 34).take 3 = ["כרבי", "מאיר", "במועד"] ∧
     (words.drop 43).take 3 = ["כרבי", "יהודה", "בתם"]) ∧
    (selected «rabbi-yose-b-chalafta» true = selected «shimon-bar-yochai» false ∧ selected «rabbi-yose-b-chalafta» false = selected «shimon-bar-yochai» true ∧ selected «rabbi-yose-b-chalafta» true ≠ selected «rabbi-yose-b-chalafta» false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Person) (e : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 37).take 5 = ["שהרי", "רבי", "שמעון", "מודה", "לו"] ∧
     (words.drop 53).take 5 = ["אנא", "כרבי", "יוסי", "סבירא", "לי"] ∧
     (words.drop 58).take 4 = ["דרבי", "יוסי", "נימוקו", "עמו"]) ∧
    (p = «rabbi-yose-b-chalafta» ∨ p = «shimon-bar-yochai» → (selected p e = selected «rabbi-yose-b-chalafta» e ↔ p = «rabbi-yose-b-chalafta» ∧ selected p (!e) = selected «rabbi-yose-b-chalafta» (!e))) := by
  refine ⟨by decide, ?_⟩
  rintro (rfl|rfl) <;> cases e <;> decide

end Talmud.NahmanAndRavaReverseTheTwoAssignments
