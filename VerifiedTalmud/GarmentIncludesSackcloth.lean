import VerifiedTalmud.Catalog
/-! 93b:20. Only a garment; the flags mark a garment and sackcloth. Plain Rabbi Elazar of the baraita is left unnamed. Sackcloth is included as well. -/
namespace Talmud.GarmentIncludesSackcloth
open Catalog

def words : List String := ["רבי", "אלעזר", "אומר", "בגד", "אין", "לי", "אלא", "בגד", "מנין", "לרבות", "שק"]

abbrev needsLaundering (garment sackcloth : Bool) : Bool := garment || sackcloth

theorem textualCase (s : Bool) :
    ((words.drop 3).take 5 = ["בגד", "אין", "לי", "אלא", "בגד"]) ∧
    (needsLaundering true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (g : Bool) :
    ((words.drop 8).take 3 = ["מנין", "לרבות", "שק"]) ∧
    (needsLaundering g true = true ∧ needsLaundering false false = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.GarmentIncludesSackcloth
