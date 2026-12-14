import VerifiedTalmud.Catalog
/-! 17a:12–13. As the days cannot be kept in reverse, so the writing cannot be read in reverse. A second verse sets remembering beside observing. -/
namespace Talmud.MegillaReadBackward
open Catalog

def paragraph12 : List String := ["גמ׳", "מה\"מ", "אמר", "רבא", "דאמר", "קרא", "ככתבם", "וכזמנם", "(אסתר", "ט,", "כז)", "מה", "זמנם", "למפרע", "לא", "אף", "כתבם", "למפרע", "לא"]
def paragraph13 : List String := ["מידי", "קריאה", "כתיבה", "הכא", "עשייה", "כתיבה", "דכתיב", "להיות", "עושים", "את", "שני", "הימים", "אלא", "מהכא", "דכתיב", "והימים", "האלה", "נזכרים", "ונעשים", "(אסתר", "ט,", "כח)", "איתקש", "זכירה", "לעשייה", "מה", "עשייה", "למפרע", "לא", "אף", "זכירה", "למפרע", "לא"]

def words : List String := paragraph12 ++ paragraph13
abbrev fulfilled (inOrder heardAll : Bool) := inOrder && heardAll
abbrev sourceHolds (verseSpeaksOfReading comparedToObserving : Bool) := verseSpeaksOfReading || comparedToObserving

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 11).take 8 = ["מה", "זמנם", "למפרע", "לא", "אף", "כתבם", "למפרע", "לא"]) ∧
    (fulfilled false h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (c : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 41).take 3 = ["איתקש", "זכירה", "לעשייה"]) ∧
    (sourceHolds false c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.MegillaReadBackward
