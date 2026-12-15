import VerifiedTalmud.Catalog
/-! 14a:24. Rav Dimi will send the opinion only if he finds someone to write it in a letter. The first flag marks finding a writer. The letter would be sent to Rav Yosef in Babylonia; with a writer found, it is sent exactly when addressed to him. -/
namespace Talmud.LetterToRavYosef
open Catalog

def words : List String := ["אמר", "אי", "אשכחיה", "דכתיב", "איגרתא", "שלחי", "ליה", "לרב", "יוסף"]

abbrev letterSent (writerFound addressedToRavYosef : Bool) : Bool := writerFound && addressedToRavYosef

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 7).take 2 = ["לרב", "יוסף"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 1).take 4 = ["אי", "אשכחיה", "דכתיב", "איגרתא"]) ∧
    (letterSent false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (y : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 5).take 4 = ["שלחי", "ליה", "לרב", "יוסף"]) ∧
    (letterSent true y = y) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.LetterToRavYosef
