import VerifiedTalmud.Catalog
/-! 81a:3–5. The seventh-day and second-day cases in Rabbi Yose’s statement both precede the exemption from a second Passover. Compare the two verbs that precede the different personal pronouns and check the explanation of retrospective effect comes after the exemption. -/
namespace Talmud.YoseRetrospectiveCases
open Catalog

def paragraph3 : List String := ["והתניא", "רבי", "יוסי", "אומר", "זב", "בעל", "שתי", "ראיות", "ששחטו", "וזרקו", "עליו", "בשביעי", "שלו", "ואחר", "כך", "ראה", "וכן", "שומרת", "יום", "כנגד", "יום", "ששחטו", "וזרקו", "עליה", "בשני", "שלה", "ואחר", "כך", "ראתה", "הרי", "אלו", "מטמאין", "משכב", "ומושב", "למפרע"]
def paragraph4 : List String := ["ופטורים", "מלעשות", "פסח", "שני"]
def paragraph5 : List String := ["אמרי", "מאי", "למפרע", "מדרבנן"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
def firstAt : Nat := 11
def secondAt : Nat := 24
def exemptionAt : Nat := 35

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 2).take 1 = ["יוסי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 1).take 3 = ["רבי", "יוסי", "אומר"] ∧
     (words.drop 11).take 2 = ["בשביעי", "שלו"] ∧
     (words.drop 24).take 2 = ["בשני", "שלה"] ∧
     (words.drop 35).take 4 = ["ופטורים", "מלעשות", "פסח", "שני"]) ∧
    (firstAt < secondAt ∧ secondAt < exemptionAt) := by
  refine ⟨by decide, ?_⟩
  unfold firstAt secondAt exemptionAt
  decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 8).take 3 = ["ששחטו", "וזרקו", "עליו"] ∧
     (words.drop 21).take 3 = ["ששחטו", "וזרקו", "עליה"] ∧
     (words.drop 39).take 4 = ["אמרי", "מאי", "למפרע", "מדרבנן"]) ∧
    (((words.drop 8).take 3).take 2 = ((words.drop 21).take 3).take 2 ∧ exemptionAt < 39) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YoseRetrospectiveCases
