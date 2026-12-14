import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 55b:6. View 1 is Rabba bar Rav Huna’s limit of two thousand cubits between bowstring and bow, stated in the preceding paragraph; view 2 is his son Rava’s, even more. One can always go back through the houses, so under view 2 no distance limits the walk. -/
namespace Talmud.BowShapedCityAndTheHouses
open Catalog

def words : List String := ["אמר", "אביי", "כוותיה", "דרבא", "בריה", "דרבה", "בר", "רב", "הונא", "מסתברא", "דאי", "בעי", "הדר", "אתי", "דרך", "בתים:"]

abbrev mayWalk (view : Nat) (distance : Nat) := decide (view = 2) || decide (distance ≤ 2000)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  if p = «rava-b-rabbah-b-rav-huna» then decide ((words.drop 3).take 6 = ["דרבא", "בריה", "דרבה", "בר", "רב", "הונא"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «rava-b-rabbah-b-rav-huna» = true ∧
     (words.drop 2).take 8 = ["כוותיה", "דרבא", "בריה", "דרבה", "בר", "רב", "הונא", "מסתברא"]) ∧
    (mayWalk 2 2500 = true ∧ mayWalk 1 2500 = false ∧ mayWalk 1 2000 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rava-b-rabbah-b-rav-huna» = true ∧
     (words.drop 10).take 5 = ["דאי", "בעי", "הדר", "אתי", "דרך"]) ∧
    (mayWalk 2 d = true) := by
  refine ⟨by decide, ?_⟩
  simp [mayWalk]

end Talmud.BowShapedCityAndTheHouses
