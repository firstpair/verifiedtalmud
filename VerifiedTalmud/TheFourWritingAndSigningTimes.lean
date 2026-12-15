import VerifiedTalmud.Catalog
/-! 17a:9. Restrict to the four adjacent or same-period cases. Night followed by day stays within a date. Take the first opinion on the other three cases as shared. The contested transition crosses the date boundary. -/
namespace Talmud.TheFourWritingAndSigningTimes
open Catalog

def words : List String := ["מתני׳", "נכתב", "ביום", "ונחתם", "ביום", "בלילה", "ונחתם", "בלילה", "בלילה", "ונחתם", "ביום", "כשר", "ביום", "ונחתם", "בלילה", "פסול", "רבי", "שמעון", "מכשיר"]

abbrev accepted (shimon dayWritten daySigned : Bool) := shimon || !dayWritten || daySigned

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 16).take 2 = ["רבי", "שמעון"]) else
  false

theorem textualCase (w s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 1).take 11 = ["נכתב", "ביום", "ונחתם", "ביום", "בלילה", "ונחתם", "בלילה", "בלילה", "ונחתם", "ביום", "כשר"]) ∧
    (accepted false w s = false ↔ w = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases s <;> decide

theorem consequence (w s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 12).take 7 = ["ביום", "ונחתם", "בלילה", "פסול", "רבי", "שמעון", "מכשיר"]) ∧
    ((accepted true w s ≠ accepted false w s) ↔ w = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases s <;> decide

end Talmud.TheFourWritingAndSigningTimes
