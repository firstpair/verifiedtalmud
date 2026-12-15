import VerifiedTalmud.Catalog
/-! 43b:2–4. Reuven, Shimon, Levi and Yehuda are hypothetical parties. Assume exclusive ownership. A claim by Shimon requires neither rival to own the field. Distinguish the original objection from the narrower testimony. Leave relative prospects of recovery open. -/
namespace Talmud.DenyingTitleWithoutAffirmingOwnership
open Catalog

def paragraph2 : List String := ["תנו", "רבנן", "מכר", "לו", "בית", "מכר", "לו", "שדה", "אין", "מעיד", "לו", "עליה", "מפני", "שאחריותו", "עליו", "מכר", "לו", "פרה", "מכר", "לו", "טלית", "מעיד", "לו", "עליה", "מפני", "שאין", "אחריותו", "עליו", "מאי", "שנא", "רישא", "ומאי", "שנא", "סיפא"]
def paragraph3 : List String := ["אמר", "רב", "ששת", "רישא", "בראובן", "שגזל", "שדה", "משמעון", "ומכרה", "ללוי", "ואתא", "יהודה", "וקא", "מערער", "דלא", "ליזיל", "שמעון", "לאסהיד", "ליה", "ללוי", "דניחא", "ליה", "דהדרא"]
def paragraph4 : List String := ["וכיון", "דאסהיד", "ליה", "דלוי", "הוא", "היכי", "מצי", "מפיק", "לה", "מיניה", "דאמר", "ידענא", "דהאי", "ארעא", "דלאו", "דיהודה", "היא", "ובההוא", "זכותא", "דקא", "מפיק", "לה", "מלוי", "ליפקה", "מיהודה"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev compatible (yehuda levi : Bool) := !yehuda && !levi

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 35).take 2 = ["רב", "ששת"]) else
  false

theorem textualCase  :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 34).take 3 = ["אמר", "רב", "ששת"] ∧
     (words.drop 48).take 9 = ["דלא", "ליזיל", "שמעון", "לאסהיד", "ליה", "ללוי", "דניחא", "ליה", "דהדרא"] ∧
     (words.drop 67).take 7 = ["דאמר", "ידענא", "דהאי", "ארעא", "דלאו", "דיהודה", "היא"]) ∧
    (∃ l : Bool, compatible false l = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (y : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 57).take 10 = ["וכיון", "דאסהיד", "ליה", "דלוי", "הוא", "היכי", "מצי", "מפיק", "לה", "מיניה"] ∧
     (words.drop 71).take 3 = ["דלאו", "דיהודה", "היא"]) ∧
    (compatible y true = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.DenyingTitleWithoutAffirmingOwnership
