import VerifiedTalmud.Catalog
/-! 10b:1. The first flag marks a flaw that arose, the second that it arose in the animal itself. There the flaw is in the animal, so its presumption of prohibition stands. Here the knife was flawed, not the animal. -/
namespace Talmud.FlawInTheKnifeNotTheAnimal
open Catalog

def words : List String := ["ומאי", "שנא", "התם", "איתילידא", "בה", "ריעותא", "בבהמה", "הכא", "סכין", "איתרעאי", "בהמה", "לא", "איתרעאי"]

abbrev animalSuspect (flawArose inAnimal : Bool) : Bool := flawArose && inAnimal

theorem textualCase (a : Bool) :
    ((words.drop 3).take 4 = ["איתילידא", "בה", "ריעותא", "בבהמה"]) ∧
    (animalSuspect true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (f : Bool) :
    ((words.drop 7).take 6 = ["הכא", "סכין", "איתרעאי", "בהמה", "לא", "איתרעאי"]) ∧
    (animalSuspect f false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.FlawInTheKnifeNotTheAnimal
