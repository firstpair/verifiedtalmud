import VerifiedTalmud.Catalog
/-! 41b:30. Fix the location outside the limit and the first opinion cited in this dispute. Accidental transport permits eating. The deliberate case is prohibited. Changing intent alone reverses the outcome in this baraita. -/
namespace Talmud.ProduceCarriedBeyondTheLimit
open Catalog

def words : List String := ["תנאי", "היא", "דתניא", "פירות", "שיצאו", "חוץ", "לתחום", "בשוגג", "יאכלו", "במזיד", "לא", "יאכלו"]

abbrev edible134 (intentional : Bool) := !intentional

theorem textualCase  :
    ((words.drop 3).take 6 = ["פירות", "שיצאו", "חוץ", "לתחום", "בשוגג", "יאכלו"]) ∧
    (edible134 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (i : Bool) :
    ((words.drop 7).take 5 = ["בשוגג", "יאכלו", "במזיד", "לא", "יאכלו"]) ∧
    (edible134 i ≠ edible134 (!i) ∧ edible134 true = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.ProduceCarriedBeyondTheLimit
