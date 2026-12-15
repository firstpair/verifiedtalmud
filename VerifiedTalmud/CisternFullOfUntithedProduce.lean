import VerifiedTalmud.Catalog
/-! 84a:11–14. First flag: the cistern is full of produce; second: the produce is untithed, so it may not be taken on Shabbat and its height stays fixed. First flag: the case is a cistern; second: its produce might be tithed, so it would diminish. A rock needs no decree; for a cistern one might decree, since at times it is full of tithed produce. -/
namespace Talmud.CisternFullOfUntithedProduce
open Catalog

def paragraph11 : List String := ["אלא", "אמר", "אביי", "הכא", "בבור", "מליאה", "פירות", "עסקינן", "והא", "חסרי"]
def paragraph12 : List String := ["בטיבלא"]
def paragraph13 : List String := ["דיקא", "נמי", "דקתני", "דומיא", "דסלע", "ש\"מ"]
def paragraph14 : List String := ["ול\"ל", "למיתנא", "בור", "ול\"ל", "למיתנא", "סלע", "צריכא", "דאי", "אשמעינן", "סלע", "דליכא", "למיגזר", "אבל", "בור", "ליגזור", "זמנין", "דמליא", "פירות", "מתוקנין", "צריכא"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14
abbrev balconyUses (full untithed : Bool) : Bool := full && untithed
abbrev decreed (isCistern mayBeTithed : Bool) : Bool := isCistern && mayBeTithed

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 2).take 1 = ["אביי"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 3).take 5 = ["הכא", "בבור", "מליאה", "פירות", "עסקינן"]) ∧
    (balconyUses true true = true ∧ balconyUses false t = false ∧ balconyUses true false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (m : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 29).take 7 = ["אבל", "בור", "ליגזור", "זמנין", "דמליא", "פירות", "מתוקנין"]) ∧
    (decreed true true = true ∧ decreed false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.CisternFullOfUntithedProduce
