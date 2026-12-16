import VerifiedTalmud.Catalog
/-! 40a:1. The answer about the people’s response at Neila is transmitted under Mar Zutra’s name or as a baraita. Both versions give Psalm 128 verses four through six, concluding with peace upon Israel. -/
namespace Talmud.TwoTransmissionsOfTheClosingPrayer
open Catalog

def words : List String := ["בנעילה", "דיומא", "דכיפורי", "מאי", "אמר", "אמר", "מר", "זוטרא", "ואמרי", "לה", "במתניתא", "(תהלים", "קכח,", "ד)", "הנה", "כי", "כן", "יברך", "גבר", "ירא", "ה'", "יברכך", "ה'", "מציון", "וראה", "בטוב", "ירושלים", "כל", "ימי", "חייך", "וראה", "בנים", "לבניך", "שלום", "על", "ישראל"]

abbrev neila481 (oral : Bool) := ((if oral then "Mar Zutra" else "baraita"),[4,5,6])

def inPassage (p : Person) : Bool :=
  if p = «mar-zutra» then decide ((words.drop 6).take 2 = ["מר", "זוטרא"]) else
  false

theorem textualCase  :
    (inPassage «mar-zutra» = true ∧
     (words.drop 5).take 6 = ["אמר", "מר", "זוטרא", "ואמרי", "לה", "במתניתא"]) ∧
    ((neila481 true).1 ≠ (neila481 false).1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    (inPassage «mar-zutra» = true ∧
     (words.drop 14).take 7 = ["הנה", "כי", "כן", "יברך", "גבר", "ירא", "ה'"] ∧
     (words.drop 24).take 6 = ["וראה", "בטוב", "ירושלים", "כל", "ימי", "חייך"] ∧
     (words.drop 30).take 6 = ["וראה", "בנים", "לבניך", "שלום", "על", "ישראל"]) ∧
    ((neila481 m).2 = [4,5,6]) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.TwoTransmissionsOfTheClosingPrayer
