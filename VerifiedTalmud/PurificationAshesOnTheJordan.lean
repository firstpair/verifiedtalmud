import VerifiedTalmud.Catalog
/-! 116b:16. An olive-bulk of a corpse was found stuck in the floor of the boat, enough to impart corpse impurity. First flag: he crosses the Jordan; second: in a boat. Purification water and ashes may not be carried across the Jordan in a boat; the decree is tied to that one incident. -/
namespace Talmud.PurificationAshesOnTheJordan
open Catalog

def words : List String := ["מאי", "מעשה", "שהיה", "דאמר", "רב", "יהודה", "אמר", "רב", "מעשה", "באדם", "שהיה", "מעביר", "מי", "חטאת", "ואפר", "חטאת", "בירדן", "ובספינה", "ונמצא", "כזית", "מן", "המת", "תחוב", "בקרקעית", "של", "ספינה", "באותה", "שעה", "אמרו", "לא", "ישא", "אדם", "מי", "חטאת", "ואפר", "חטאת", "ויעבירם", "בירדן", "ובספינה:"]

abbrev mayCarry (onJordan inBoat : Bool) : Bool := !(onJordan && inBoat)
abbrev oliveBulks : Nat := 1

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 3).take 3 = ["דאמר", "רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 6).take 2 = ["אמר", "רב"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 18).take 8 = ["ונמצא", "כזית", "מן", "המת", "תחוב", "בקרקעית", "של", "ספינה"]) ∧
    (oliveBulks = 1 ∧ oliveBulks ≥ 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 29).take 9 = ["לא", "ישא", "אדם", "מי", "חטאת", "ואפר", "חטאת", "ויעבירם", "בירדן"]) ∧
    (mayCarry true true = false ∧ mayCarry false b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.PurificationAshesOnTheJordan
