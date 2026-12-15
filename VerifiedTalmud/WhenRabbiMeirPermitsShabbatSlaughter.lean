import VerifiedTalmud.Catalog
/-! 15a:16. The Gemara begins its answer: “when he permits”, that is, the consumption of an animal slaughtered on Shabbat. The flags mark a permission and an inadvertent slaughter. It is Rabbi Meir who permits eating from an animal slaughtered on Shabbat. The flag marks slaughter on Shabbat. -/
namespace Talmud.WhenRabbiMeirPermitsShabbatSlaughter
open Catalog

def words : List String := ["כי", "שרי", "רבי", "מאיר"]

abbrev permits (p : Person) (onShabbat : Bool) : Bool := decide (p = «rabbi-meir») && onShabbat
abbrev eatToday (permitted inadvertent : Bool) : Bool := permitted && inadvertent

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 2).take 2 = ["רבי", "מאיר"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 2 = ["כי", "שרי"]) ∧
    (eatToday true i = i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 2).take 2 = ["רבי", "מאיר"]) ∧
    (permits «rabbi-meir» s = s ∧ eatToday (permits «rabbi-meir» s) true = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.WhenRabbiMeirPermitsShabbatSlaughter
