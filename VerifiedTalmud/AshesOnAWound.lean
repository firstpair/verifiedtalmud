import VerifiedTalmud.Catalog
/-! 21a:14. View 1 is his practice; the concern is that ashes on the skin look like a tattoo. View 2 is Rav Ashi’s: where there is a wound, the wound shows what the ashes are for. -/
namespace Talmud.AshesOnAWound
open Catalog

def words : List String := ["רב", "ביבי", "בר", "אביי", "קפיד", "אפי'", "אריבדא", "דכוסילתא", "רב", "אשי", "אמר", "כל", "מקום", "שיש", "שם", "מכה", "מכתו", "מוכיח", "עליו:"]

abbrev avoided (view : Nat) (ashes woundPresent : Bool) := ashes && (view == 1 || !woundPresent)

def inPassage (p : Person) : Bool :=
  if p = «rav-bivi-b-abaye» then decide ((words.drop 1).take 3 = ["ביבי", "בר", "אביי"]) else
  if p = «rav-ashi» then decide ((words.drop 8).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-bivi-b-abaye» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 6).take 2 = ["אריבדא", "דכוסילתא"]) ∧
    (avoided 1 a true = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (w : Bool) :
    (inPassage «rav-bivi-b-abaye» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 11).take 7 = ["כל", "מקום", "שיש", "שם", "מכה", "מכתו", "מוכיח"]) ∧
    (avoided 2 true w = true ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.AshesOnAWound
