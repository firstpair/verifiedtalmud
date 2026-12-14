import VerifiedTalmud.Catalog
/-! 79a:5. The first flag marks a ditch, the second a house; a ditch stands to be filled, a house does not. The first flag marks that something was placed inside, the second that the place stands to be filled; a house does not, so the straw does not reduce it. -/
namespace Talmud.HouseAndDitchFilledWithStraw
open Catalog

def words : List String := ["רב", "אשי", "אמר", "בית", "אחריץ", "קא", "רמית", "בשלמא", "חריץ", "למיטיימיה", "קאי", "אלא", "בית", "למיטיימיה", "קאי:"]

abbrev standsToBeFilled (isDitch isHouse : Bool) := isDitch && !isHouse
abbrev nullifiesPartition (placedInside standsFilled : Bool) := placedInside && standsFilled

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 3 = ["רב", "אשי", "אמר"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 7).take 4 = ["בשלמא", "חריץ", "למיטיימיה", "קאי"]) ∧
    (standsToBeFilled true h = !h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 3).take 4 = ["בית", "אחריץ", "קא", "רמית"]) ∧
    (nullifiesPartition p false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.HouseAndDitchFilledWithStraw
