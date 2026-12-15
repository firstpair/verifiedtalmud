import VerifiedTalmud.Catalog
/-! 5a:13. Illustrate adjustment by capping a fixed assessment at available means. No precise valuation schedule or resolution is inferred. Use natural-number subtraction so the gap is zero when means suffice. -/
namespace Talmud.AffordabilityOfAnAltarValuation
open Catalog

def words : List String := ["בעי", "רבא", "ערכי", "עלי", "לגבי", "מזבח", "מהו", "נידון", "בהשג", "יד", "או", "אין", "נידון", "בהשג", "יד"]

abbrev amount (adjust : Bool) (means fixed : Nat) := if adjust then min means fixed else fixed

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase (m f : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 7 = ["בעי", "רבא", "ערכי", "עלי", "לגבי", "מזבח", "מהו"] ∧
     (words.drop 7).take 8 = ["נידון", "בהשג", "יד", "או", "אין", "נידון", "בהשג", "יד"]) ∧
    (amount true m f ≠ amount false m f ↔ m < f) := by
  refine ⟨by decide, ?_⟩
  simp [amount]; omega

theorem consequence (m f : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 7).take 8 = ["נידון", "בהשג", "יד", "או", "אין", "נידון", "בהשג", "יד"]) ∧
    (amount false m f - amount true m f = f - m) := by
  refine ⟨by decide, ?_⟩
  simp [amount]; omega

end Talmud.AffordabilityOfAnAltarValuation
