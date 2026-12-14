import VerifiedTalmud.Catalog
/-! 124a:25–26. A true flag attaches the statement to the first clause of the Mishnah and a false flag to the last. Ravin and those who came down with him attach it to the first clause, so the difficulty remains and Rav Pappa’s answer is invoked. -/
namespace Talmud.NotEvenFromJoshua
open Catalog

def paragraph25 : List String := ["א\"ל", "מר", "אסיפא", "מתני", "לה", "א\"ל", "אין", "ואלא", "עולא", "ארישא", "אמרה", "ניהליכו", "א\"ל", "אין", "א\"ל", "האלהים", "אי", "אמר", "לי", "יהושע", "בן", "נון", "משמיה", "לא", "צייתנא", "ליה"]
def paragraph26 : List String := ["כי", "אתא", "רבין", "וכל", "נחותי", "אמרוה", "ארישא", "ואלא", "קשיא", "כדאמר", "רב", "פפא"]

def words : List String := paragraph25 ++ paragraph26
abbrev accepted (onFirstClause : Bool) := !onFirstClause

def inPassage (p : Person) : Bool :=
  if p = «joshua» then decide ((words.drop 19).take 3 = ["יהושע", "בן", "נון"]) else
  if p = «ravin» then decide ((words.drop 28).take 1 = ["רבין"]) else
  if p = «rav-pappa» then decide ((words.drop 37).take 1 = ["פפא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «joshua» = true ∧
     inPassage «ravin» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 16).take 10 = ["אי", "אמר", "לי", "יהושע", "בן", "נון", "משמיה", "לא", "צייתנא", "ליה"]) ∧
    (accepted a = true ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «joshua» = true ∧
     inPassage «ravin» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 26).take 7 = ["כי", "אתא", "רבין", "וכל", "נחותי", "אמרוה", "ארישא"]) ∧
    (accepted true = false ∧ (accepted a = false ↔ a = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.NotEvenFromJoshua
