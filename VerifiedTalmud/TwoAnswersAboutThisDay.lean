import VerifiedTalmud.Catalog
/-! 28b:8. In the question about Rabbi Yosei HaGelili’s teaching, hold the phrase this day fixed and vary adjacency. The second account declines to interpret juxtaposition. It is an alternative explanation. -/
namespace Talmud.TwoAnswersAboutThisDay
open Catalog

def words : List String := ["דר'", "יוסי", "הגלילי", "מנא", "ליה", "אי", "בעית", "אימא", "מדסמיך", "ליה", "היום", "אי", "בעית", "אימא", "סמוכין", "לא", "דריש"]

abbrev useJuxtaposition (first : Bool) := first
abbrev inferFromNearness (first adjacent : Bool) := useJuxtaposition first && adjacent

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 0).take 3 = ["דר'", "יוסי", "הגלילי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 3).take 8 = ["מנא", "ליה", "אי", "בעית", "אימא", "מדסמיך", "ליה", "היום"]) ∧
    (inferFromNearness true a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 11).take 6 = ["אי", "בעית", "אימא", "סמוכין", "לא", "דריש"]) ∧
    (inferFromNearness true a ≠ inferFromNearness false a ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TwoAnswersAboutThisDay
