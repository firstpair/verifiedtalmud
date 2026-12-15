import VerifiedTalmud.Catalog
/-! 105b:4. Use remedy for the special need to restore a person’s ritual standing. Distinguish retrospective acceptance from prospective permission in the proposed explanation. -/
namespace Talmud.ShimonOnProspectiveStipulations
open Catalog

def words : List String := ["אימר", "דאמר", "רבי", "שמעון", "מייתי", "ומתני", "לכתחילה", "לתקוני", "גברא", "אבל", "בעלמא", "דיעבד", "אין", "לכתחילה", "לא"]

abbrev accepted (remedy completed : Bool) := remedy || completed

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 2).take 2 = ["רבי", "שמעון"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 9 = ["אימר", "דאמר", "רבי", "שמעון", "מייתי", "ומתני", "לכתחילה", "לתקוני", "גברא"]) ∧
    (accepted r false = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 9).take 6 = ["אבל", "בעלמא", "דיעבד", "אין", "לכתחילה", "לא"]) ∧
    ((accepted r true ≠ accepted r false) ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ShimonOnProspectiveStipulations
