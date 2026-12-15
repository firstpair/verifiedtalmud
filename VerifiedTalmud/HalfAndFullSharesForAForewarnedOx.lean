import VerifiedTalmud.Catalog
/-! 53b:4. For a forewarned ox Abaye follows the Rabbis and assigns half. The input is one half of the damage to avoid rounding. Ravina assigns the whole loss to the remaining party in this version. The increase equals one half. The bare name Ravina leaves his catalog identity uncertain. -/
namespace Talmud.HalfAndFullSharesForAForewarnedOx
open Catalog

def words : List String := ["איכא", "דאמרי", "אביי", "אמר", "ח\"נ", "רבינא", "אמר", "כוליה", "נזק", "הא", "והא", "במועד", "הא", "כרבנן", "והא", "כר'", "נתן"]

abbrev payment (natan : Bool) (half : Nat) := if natan then half + half else half

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 2).take 1 = ["אביי"]) else
  if p = «rabbi-natan-habavli» then decide ((words.drop 15).take 2 = ["כר'", "נתן"]) else
  false

theorem textualCase (h : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 0).take 5 = ["איכא", "דאמרי", "אביי", "אמר", "ח\"נ"] ∧
     (words.drop 9).take 3 = ["הא", "והא", "במועד"]) ∧
    (payment false h + payment false h = 2*h) := by
  refine ⟨by decide, ?_⟩
  simp [payment]; omega

theorem consequence (h : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 5).take 4 = ["רבינא", "אמר", "כוליה", "נזק"] ∧
     (words.drop 12).take 5 = ["הא", "כרבנן", "והא", "כר'", "נתן"]) ∧
    (payment true h = payment false h + h) := by
  refine ⟨by decide, ?_⟩
  simp [payment]

end Talmud.HalfAndFullSharesForAForewarnedOx
