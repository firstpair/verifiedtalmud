import VerifiedTalmud.Catalog
/-! 67a:11–12. The first flag marks an inciter to idol worship, the second a capital case. Rav Pappa says the phrase concerns hiding witnesses to catch him. The baraita says witnesses are hidden for no one liable to death except the inciter. -/
namespace Talmud.HiddenWitnessesForTheInciter
open Catalog

def paragraph11 : List String := ["רב", "פפא", "אמר", "כי", "קתני", "מסית", "זה", "הדיוט", "להכמנה"]
def paragraph12 : List String := ["דתניא", "ושאר", "כל", "חייבי", "מיתות", "שבתורה", "אין", "מכמינין", "עליהן", "חוץ", "מזו"]

def words : List String := paragraph11 ++ paragraph12
abbrev mayHideWitnesses (inciter capitalCase : Bool) : Bool := capitalCase && inciter

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 3).take 6 = ["כי", "קתני", "מסית", "זה", "הדיוט", "להכמנה"]) ∧
    (mayHideWitnesses true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 15).take 5 = ["אין", "מכמינין", "עליהן", "חוץ", "מזו"]) ∧
    (mayHideWitnesses false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.HiddenWitnessesForTheInciter
