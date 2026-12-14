import VerifiedTalmud.Catalog
/-! 45b:1–2. The flags mark a communal offering, a gentile’s offering and an intentional act. Acceptance depends on the act being unwitting. The Sages before Rav Pappa say this is not Rabbi Yose, who is stringent in all the cases. -/
namespace Talmud.AcceptanceBySinner
open Catalog

def paragraph1 : List String := ["במזיד", "לא", "הורצה", "בד\"א", "ביחיד", "אבל", "בציבור", "בין", "בשוגג", "בין", "במזיד", "הורצה", "ובעובדי", "כוכבי'", "בין", "בשוגג", "ובין", "במזיד", "לא", "הורצה"]
def paragraph2 : List String := ["אמרוה", "רבנן", "קמיה", "דרב", "פפא", "כמאן", "דלא", "כרבי", "יוסי", "דאי", "רבי", "יוסי", "האמר", "בכולן", "אני", "רואה", "להחמיר"]

def words : List String := paragraph1 ++ paragraph2
abbrev accepted (community gentile intentional : Bool) := !gentile && (community || !intentional)

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 24).take 1 = ["פפא"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 28).take 1 = ["יוסי"]) else
  false

theorem textualCase (c i : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 4).take 8 = ["ביחיד", "אבל", "בציבור", "בין", "בשוגג", "בין", "במזיד", "הורצה"] ∧
     (words.drop 12).take 8 = ["ובעובדי", "כוכבי'", "בין", "בשוגג", "ובין", "במזיד", "לא", "הורצה"]) ∧
    (accepted true false i = true ∧ accepted c true i = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases i <;> decide

theorem consequence (i : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 0).take 3 = ["במזיד", "לא", "הורצה"] ∧
     (words.drop 29).take 8 = ["דאי", "רבי", "יוסי", "האמר", "בכולן", "אני", "רואה", "להחמיר"]) ∧
    (accepted false false i = true ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.AcceptanceBySinner
