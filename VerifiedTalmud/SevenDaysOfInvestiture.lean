import VerifiedTalmud.Catalog
/-! 5a:6–8. The first flag marks the view that all written there is indispensable, the second a rule that is indispensable in later generations. Sequestration for seven days hinders on the first view but not on the second. On the first view seven days of wearing the garments and seven of anointing are required; on the other a single day suffices. -/
namespace Talmud.SevenDaysOfInvestiture
open Catalog

def paragraph6 : List String := ["רב", "פפא", "אמר", "פרישת", "שבעה", "איכא", "בינייהו", "למ\"ד", "כל", "הכתוב", "בהן", "מעכב", "בהן", "מעכבא", "למ\"ד", "דבר", "שאינו", "מעכב", "לדורות", "אינו", "מעכב", "בהן", "לא", "מעכבא"]
def paragraph7 : List String := ["ולדורות", "מנא", "לן", "דלא", "מעכבא", "מדקא", "תני", "מתקינין", "ולא", "קתני", "מפרישין"]
def paragraph8 : List String := ["רבינא", "אמר", "ריבוי", "שבעה", "ומשיחה", "שבעה", "איכא", "בינייהו", "למ\"ד", "כל", "הכתוב", "בהן", "מעכב", "בהן", "מעכבא", "למ\"ד", "דבר", "שאין", "מעכב", "לדורות", "אין", "מעכב", "בהן", "לא", "מעכבא"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev indispensable (allWrittenView forGenerations : Bool) : Bool := allWrittenView || forGenerations
abbrev daysRequired (allWrittenView : Bool) : Nat := if allWrittenView then 7 else 1

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 3 = ["רב", "פפא", "אמר"]) else
  if p = «ravina-(i)» then decide ((words.drop 35).take 2 = ["רבינא", "אמר"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 3).take 4 = ["פרישת", "שבעה", "איכא", "בינייהו"]) ∧
    (indispensable true g = true ∧ indispensable false false = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 37).take 6 = ["ריבוי", "שבעה", "ומשיחה", "שבעה", "איכא", "בינייהו"]) ∧
    (daysRequired true = 7 ∧ daysRequired false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SevenDaysOfInvestiture
