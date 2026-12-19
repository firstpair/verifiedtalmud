import VerifiedTalmud.Catalog
/-! 58a:8–9. Impure. Busy hands. -/
namespace Talmud.BusyHands
open Catalog

def paragraph8 : List String := ["ולא", "מחזקינן", "טומאה", "ממקום", "למקום", "והתניא", "נמצאת", "על", "קשרי", "אצבעותיה", "טמאה", "מפני", "שידים", "עסקניות", "הן"]
def paragraph9 : List String := ["מאי", "טעמא", "לאו", "משום", "דאמרינן", "בדקה", "בחד", "ידא", "ונגעה", "באידך", "ידא", "לא", "שאני", "ידה", "דכולה", "עבידא", "דנגעה"]

def words : List String := paragraph8 ++ paragraph9
abbrev impure5110 : Bool := true

theorem textualCase  :
    ((words.drop 6).take 5 = ["נמצאת", "על", "קשרי", "אצבעותיה", "טמאה"]) ∧
    (impure5110 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 4 = ["מפני", "שידים", "עסקניות", "הן"]) ∧
    (impure5110 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BusyHands
