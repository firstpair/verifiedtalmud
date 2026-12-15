import VerifiedTalmud.Catalog
/-! 86b:7–8. In the baraita’s architectural comparison light spreads toward the wide side. The Temple windows broaden toward the outside. The two coordinates concern divine need for illumination and the light’s function as public testimony. -/
namespace Talmud.OutwardLightAndPublicTestimony
open Catalog

def paragraph7 : List String := ["(מלכים", "א", "ו,", "ד)", "ויעש", "לבית", "חלוני", "שקופים", "אטומים", "תנא", "שקופין", "[מבפנים]", "ואטומים", "[מבחוץ]", "לא", "לאורה", "אני", "צריך"]
def paragraph8 : List String := ["(ויקרא", "כד,", "ג)", "מחוץ", "לפרכת", "העדות", "באהל", "מועד", "עדות", "הוא", "לכל", "באי", "עולם", "שהשכינה", "שורה", "בישראל"]

def words : List String := paragraph7 ++ paragraph8
inductive Direction where | inward | outward deriving DecidableEq
open Direction
abbrev spread (wideInside : Bool) := if wideInside then inward else outward
abbrev reading (needsLight witness : Bool) := !needsLight && witness

theorem textualCase (w : Bool) :
    ((words.drop 4).take 5 = ["ויעש", "לבית", "חלוני", "שקופים", "אטומים"] ∧
     (words.drop 10).take 4 = ["שקופין", "[מבפנים]", "ואטומים", "[מבחוץ]"]) ∧
    (spread w = outward ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (n w : Bool) :
    ((words.drop 14).take 4 = ["לא", "לאורה", "אני", "צריך"] ∧
     (words.drop 26).take 8 = ["עדות", "הוא", "לכל", "באי", "עולם", "שהשכינה", "שורה", "בישראל"]) ∧
    (reading n w = true ↔ n = false ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases w <;> decide

end Talmud.OutwardLightAndPublicTestimony
