import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 156a:4. The flags mark stirring in the directions of warp and woof and stirring in the usual way. Only the unusual pattern counts as a change. The flags mark pouring it into another vessel and stirring warp-and-woof. Pouring mixes it; warp-and-woof stirring alone does not. -/
namespace Talmud.WarpAndWoofStirring
open Catalog

def words : List String := ["היכי", "משני", "אמר", "רב", "יימר", "בר", "שלמיא", "משמיה", "דאביי", "שתי", "וערב", "והא", "לא", "מערב", "שפיר", "אמר", "רב", "יהודה", "מנערו", "לכלי"]

abbrev altered (warpAndWoof usualStir : Bool) : Bool := warpAndWoof && !usualStir
abbrev mixesWell (pours warpAndWoof : Bool) : Bool := pours || !warpAndWoof

def inPassage (p : Person) : Bool :=
  if p = «rav-yeimar-b-shelemya» then decide ((words.drop 3).take 4 = ["רב", "יימר", "בר", "שלמיא"]) else
  if p = «abaye» then decide ((words.drop 7).take 2 = ["משמיה", "דאביי"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 15).take 3 = ["אמר", "רב", "יהודה"]) else
  false

theorem textualCase (w u : Bool) :
    (inPassage «rav-yeimar-b-shelemya» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 7).take 4 = ["משמיה", "דאביי", "שתי", "וערב"]) ∧
    (altered w u = true ↔ w = true ∧ u = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases u <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-yeimar-b-shelemya» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 15).take 5 = ["אמר", "רב", "יהודה", "מנערו", "לכלי"]) ∧
    (mixesWell p true = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.WarpAndWoofStirring
