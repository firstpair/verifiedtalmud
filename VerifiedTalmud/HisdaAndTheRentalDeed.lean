import VerifiedTalmud.Catalog
/-! 79b:1. The proposed rental of movable property fails the passage’s test for the acquisition being discussed. Among the two proposed readings land alone satisfies this particular test. The classification does not concern written records in general. -/
namespace Talmud.HisdaAndTheRentalDeed
open Catalog

def words : List String := ["שכירות", "דמטלטלין", "מטלטלי", "בני", "שטרא", "נינהו", "אמר", "רב", "חסדא", "שכירות", "דקרקע:"]

inductive Property where | movables | land deriving DecidableEq
abbrev fitsDeed (p : Property) := decide (p = .land)

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 7).take 2 = ["רב", "חסדא"]) else
  false

theorem textualCase  :
    (inPassage «rav-chisda» = true ∧
     (words.drop 0).take 6 = ["שכירות", "דמטלטלין", "מטלטלי", "בני", "שטרא", "נינהו"]) ∧
    (fitsDeed .movables = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-chisda» = true ∧
     (words.drop 6).take 5 = ["אמר", "רב", "חסדא", "שכירות", "דקרקע:"]) ∧
    ([Property.movables,.land].filter fitsDeed = [.land]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HisdaAndTheRentalDeed
