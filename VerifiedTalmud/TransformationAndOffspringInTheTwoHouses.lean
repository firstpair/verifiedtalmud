import VerifiedTalmud.Catalog
/-! 94a:1–3. Compare the original prohibited item, its transformed form and offspring. The argument concerns suitability as an offering. Both exclude offspring from this prohibition. The amplification remains unexplained for Beit Hillel despite that common outcome. -/
namespace Talmud.TransformationAndOffspringInTheTwoHouses
open Catalog

def paragraph1 : List String := ["דמאספורק", "בית", "שמאי", "אוסרין", "וב\"ה", "מתירין", "מאי", "טעמיה", "דבית", "שמאי", "אמר", "קרא", "(דברים", "כג,", "יט)", "גם", "שניהם", "לרבות", "שינוייהם", "ובית", "הלל", "אמר", "קרא", "הם", "ולא", "שינוייהם"]
def paragraph2 : List String := ["ובית", "שמאי", "הא", "כתיב", "הם", "ההוא", "מיבעי", "ליה", "הם", "ולא", "ולדותיהם", "ובית", "הלל", "תרתי", "שמעת", "מינה", "הם", "ולא", "שינוייהם", "הם", "ולא", "ולדותיהם"]
def paragraph3 : List String := ["ובית", "הלל", "נמי", "הכתיב", "גם", "גם", "לב\"ה", "קשיא"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
inductive Form where | original | changed | offspring deriving DecidableEq
open Form
abbrev barred (shammai : Bool) (f : Form) := f = original ∨ (shammai = true ∧ f = changed)

theorem textualCase (f : Form) :
    ((words.drop 15).take 4 = ["גם", "שניהם", "לרבות", "שינוייהם"] ∧
     (words.drop 23).take 3 = ["הם", "ולא", "שינוייהם"]) ∧
    ((barred true f ∧ ¬ barred false f) ↔ f = changed) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (s : Bool) :
    ((words.drop 34).take 3 = ["הם", "ולא", "ולדותיהם"] ∧
     (words.drop 53).take 3 = ["גם", "לב\"ה", "קשיא"]) ∧
    (¬ barred s offspring ∧ barred s original ∧ (barred s changed ↔ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TransformationAndOffspringInTheTwoHouses
