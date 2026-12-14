import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 16a:3–4. Rags smaller than three by three handbreadths no longer receive impurity, yet they remain unfit for roofing because they came from vessels. Remnants of mats of papyrus or reed grass may not be used for roofing even when reduced below their size; the model records a remnant of side 1. -/
namespace Talmud.RagsOfWornVesselsOnTheSukka
open Catalog

def paragraph3 : List String := ["גופא", "אמר", "ר'", "אמי", "בר", "טביומי", "סככה", "בבלאי", "כלים", "פסולה", "מאי", "בלאי", "כלים", "אמר", "אביי", "מטלניות", "שאין", "בהם", "שלש", "על", "שלש", "דלא", "חזיין", "לא", "לעניים", "ולא", "לעשירים"]
def paragraph4 : List String := ["תניא", "כוותיה", "דרבי", "אמי", "בר", "טביומי", "מחצלת", "של", "שיפא", "ושל", "גמי", "שיריה", "אע\"פ", "שנפחתו", "מכשיעורה", "אין", "מסככין", "בהן"]

def words : List String := paragraph3 ++ paragraph4
abbrev susceptible (wasVessel : Bool) (side : Nat) : Bool := wasVessel && decide (side ≥ 3)
abbrev fitRoofing (wasVessel : Bool) (side : Nat) : Bool := !wasVessel

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ami-b-tavyomei» then decide ((words.drop 3).take 3 = ["אמי", "בר", "טביומי"]) else
  if p = «abaye» then decide ((words.drop 14).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-ami-b-tavyomei» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 15).take 6 = ["מטלניות", "שאין", "בהם", "שלש", "על", "שלש"]) ∧
    (susceptible true 2 = false ∧ fitRoofing true 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-ami-b-tavyomei» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 42).take 3 = ["אין", "מסככין", "בהן"]) ∧
    (fitRoofing true 1 = false ∧ fitRoofing false 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RagsOfWornVesselsOnTheSukka
