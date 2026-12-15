import VerifiedTalmud.Catalog
/-! 27a:1. The second grant expressly designates Akiva for the poor. Compare the three words following the respective grant descriptions. Treat avoiding transport and a legal requirement as two sufficient reasons. The first alone explains the observation. -/
namespace Talmud.TitheRentalAndTransport
open Catalog

def words : List String := ["נתון", "לו", "ליהושע", "ומקומו", "מושכר", "לו", "ועישור", "אחר", "שאני", "עתיד", "למוד", "נתון", "לו", "לעקיבא", "בן", "יוסף", "כדי", "שיזכה", "בו", "לעניים", "ומקומו", "מושכר", "לו", "ש\"מ", "בעינן", "צבורים", "בה", "שאני", "התם", "כי", "היכי", "דלא", "ליטרחינהו"]

abbrev firstRent := (words.drop 3).take 3
abbrev secondRent := (words.drop 20).take 3
abbrev rentHere (required spareTravel : Bool) := required || spareTravel

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 2).take 1 = ["ליהושע"]) else
  if p = «rabbi-akiva» then decide ((words.drop 13).take 3 = ["לעקיבא", "בן", "יוסף"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 6 = ["נתון", "לו", "ליהושע", "ומקומו", "מושכר", "לו"] ∧
     (words.drop 11).take 12 = ["נתון", "לו", "לעקיבא", "בן", "יוסף", "כדי", "שיזכה", "בו", "לעניים", "ומקומו", "מושכר", "לו"]) ∧
    («rabbi-yehoshua-b-hananyah» ≠ «rabbi-akiva» ∧ firstRent = secondRent) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 23).take 4 = ["ש\"מ", "בעינן", "צבורים", "בה"] ∧
     (words.drop 27).take 6 = ["שאני", "התם", "כי", "היכי", "דלא", "ליטרחינהו"]) ∧
    (rentHere true t = rentHere false t ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TitheRentalAndTransport
