import VerifiedTalmud.Catalog
/-! 65a:1–2. Count additional daughters beyond the two distinct endpoints. The objection supplies a first-group counterexample to inferring nonexistence from failure to list. -/
namespace Talmud.TheUnlistedMiddleDaughter
open Catalog

def paragraph1 : List String := ["אמצעית", "שבכת", "שניה", "תשתרי", "הכא", "במאי", "עסקינן", "בשאין", "שם", "אלא", "גדולה", "וקטנה"]
def paragraph2 : List String := ["והכי", "נמי", "מסתברא", "דאם", "איתא", "דאיכא", "ליתנייה", "ולטעמיך", "אמצעית", "שבכת", "ראשונה", "דודאי", "ספיקא", "ואסירא", "ליה", "מי", "קתני", "לה"]

def words : List String := paragraph1 ++ paragraph2
abbrev omitted (existsHere listed : Bool) := existsHere && !listed
abbrev middle (size : Nat) := 2 < size

theorem textualCase (n : Nat) :
    ((words.drop 0).take 4 = ["אמצעית", "שבכת", "שניה", "תשתרי"] ∧
     (words.drop 7).take 5 = ["בשאין", "שם", "אלא", "גדולה", "וקטנה"]) ∧
    (middle (2+n) ↔ 0 < n) := by
  refine ⟨by decide, ?_⟩
  unfold middle; omega

theorem consequence  :
    ((words.drop 15).take 4 = ["דאם", "איתא", "דאיכא", "ליתנייה"] ∧
     (words.drop 19).take 11 = ["ולטעמיך", "אמצעית", "שבכת", "ראשונה", "דודאי", "ספיקא", "ואסירא", "ליה", "מי", "קתני", "לה"]) ∧
    (omitted true false = true ∧ omitted false false = false ∧ ¬ (∀ e : Bool, omitted e false = false)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheUnlistedMiddleDaughter
