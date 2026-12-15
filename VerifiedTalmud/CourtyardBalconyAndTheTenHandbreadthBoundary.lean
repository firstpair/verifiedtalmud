import VerifiedTalmud.Catalog
/-! 91b:1–3. Assume each group made its own eruv. Measure height in whole handbreadths. In the cited Rabbis’ case of a single domain, balcony access is independent of height. -/
namespace Talmud.CourtyardBalconyAndTheTenHandbreadthBoundary
open Catalog

def paragraph1 : List String := ["ת\"ש", "אנשי", "חצר", "ואנשי", "מרפסת", "ששכחו", "ולא", "עירבו", "כל", "שגבוה", "י'", "טפחים", "למרפסת", "פחות", "מכאן", "לחצר", "בד\"א", "שהיו", "אלו", "של", "רבים", "ואלו", "של", "רבים", "ועירבו", "אלו", "לעצמן", "ואלו", "לעצמן", "או", "של", "יחידים", "שאין", "צריכין", "לערב"]
def paragraph2 : List String := ["אבל", "היו", "של", "רבים", "ושכחו", "ולא", "עירבו", "גג", "וחצר", "ואכסדרה", "ומרפסת", "כולן", "רשות", "אחת", "הן"]
def paragraph3 : List String := ["טעמא", "דלא", "עירבו", "הא", "עירבו", "לא", "הא", "מני", "רבנן", "היא"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev balcony (height : Nat) := 10 ≤ height
abbrev shared (separateEruvin : Bool) (height : Nat) := !separateEruvin || decide (balcony height)

theorem textualCase (h : Nat) :
    ((words.drop 8).take 8 = ["כל", "שגבוה", "י'", "טפחים", "למרפסת", "פחות", "מכאן", "לחצר"]) ∧
    ((¬ balcony h ∧ balcony (h+1)) ↔ h = 9) := by
  refine ⟨by decide, ?_⟩
  unfold balcony
  omega

theorem consequence (h : Nat) :
    ((words.drop 42).take 8 = ["גג", "וחצר", "ואכסדרה", "ומרפסת", "כולן", "רשות", "אחת", "הן"] ∧
     (words.drop 56).take 4 = ["הא", "מני", "רבנן", "היא"]) ∧
    (shared false h = true) := by
  refine ⟨by decide, ?_⟩
  simp [shared]

end Talmud.CourtyardBalconyAndTheTenHandbreadthBoundary
