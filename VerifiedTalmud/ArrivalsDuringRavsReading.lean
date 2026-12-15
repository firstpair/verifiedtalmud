import VerifiedTalmud.Catalog
/-! 22a:25. The aligned discussion assigns the two concerns to late arrivals and early departures. If both are possible each has its own corresponding concern. For the distinction drawn in Rav’s presence, hold arrivals possible and vary departure. The first concern alone cannot establish the second. -/
namespace Talmud.ArrivalsDuringRavsReading
open Catalog

def words : List String := ["אי", "הכי", "לאחריה", "נמי", "לבריך", "שאני", "היכא", "דיתיב", "רב", "דמיעל", "עיילי"]

abbrev concerns (arrivals departures : Bool) := (arrivals,departures)

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 8).take 1 = ["רב"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     (words.drop 0).take 5 = ["אי", "הכי", "לאחריה", "נמי", "לבריך"]) ∧
    (concerns true true = (true,true)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 5).take 6 = ["שאני", "היכא", "דיתיב", "רב", "דמיעל", "עיילי"]) ∧
    ((concerns true d).1 = true ∧ (concerns true d).2 = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.ArrivalsDuringRavsReading
