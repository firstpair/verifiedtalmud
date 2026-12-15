import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 67a:7. Mattitya bar Yehuda: their water is still, like water in vessels. He is identified with mattityah-b-yehuda (catalog spelling בן יהודה). The flags mark still water and a vessel. Their water flows and is not still like vessels. -/
namespace Talmud.StillWaterLikeVessels
open Catalog

def words : List String := ["ואיפוך", "אנא", "כדתני", "מתתיה", "דתני", "מתתיה", "בר", "יהודה", "מאי", "ראית", "לרבות", "בורות", "שיחין", "ומערות", "להתירא", "ולהוציא", "חריצין", "ונעיצין", "לאיסורא", "מרבה", "אני", "בורות", "שיחין", "ומערות", "שהן", "עצורים", "ככלים", "ומוציא", "אני", "חריצין", "ונעיצין", "שאין", "עצורין", "ככלים"]

abbrev fishPermittedWithoutScales (stillWater : Bool) (inVessel : Bool) : Bool := stillWater || inVessel

def inPassage (p : Person) : Bool :=
  if p = «mattityah-b-yehuda» then decide ((words.drop 5).take 3 = ["מתתיה", "בר", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «mattityah-b-yehuda» = true ∧
     (words.drop 19).take 8 = ["מרבה", "אני", "בורות", "שיחין", "ומערות", "שהן", "עצורים", "ככלים"]) ∧
    (fishPermittedWithoutScales true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «mattityah-b-yehuda» = true ∧
     (words.drop 27).take 7 = ["ומוציא", "אני", "חריצין", "ונעיצין", "שאין", "עצורין", "ככלים"]) ∧
    (fishPermittedWithoutScales false false = false ∧ fishPermittedWithoutScales s true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.StillWaterLikeVessels
