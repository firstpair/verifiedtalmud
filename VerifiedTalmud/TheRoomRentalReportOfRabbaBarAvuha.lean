import VerifiedTalmud.Catalog
/-! 6a:14. The repeated reporting verb identifies Rabba bar Avuha as the source and Nachman as transmitter. Read the opening with 6b.1. For the projections and wall cavities the distance from the room is at most four cubits. Whole cubits are used here. The courtyard opinions are separate. -/
namespace Talmud.TheRoomRentalReportOfRabbaBarAvuha
open Catalog

def words : List String := ["אמר", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה", "המשכיר", "בית", "לחבירו"]

abbrev reach123 (distance : Nat) := distance ≤ 4

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 1).take 2 = ["רב", "נחמן"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 4).take 3 = ["רבה", "בר", "אבוה"]) else
  false

theorem textualCase  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 0).take 7 = ["אמר", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה"]) ∧
    (words[0]? = words[3]? ∧ words.drop 7 = ["המשכיר","בית","לחבירו"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 7).take 3 = ["המשכיר", "בית", "לחבירו"]) ∧
    (reach123 4 ∧ (¬ reach123 d ↔ 5 ≤ d)) := by
  refine ⟨by decide, ?_⟩
  unfold reach123
  omega

end Talmud.TheRoomRentalReportOfRabbaBarAvuha
