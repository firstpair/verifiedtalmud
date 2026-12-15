import VerifiedTalmud.Catalog
/-! 70b:6–7. Use the passage’s premises that intervention is required and that a remedy is available. These are features of the argument. Use only the feature raised against each analogy by the respective interlocutor. -/
namespace Talmud.TwoAnalogiesForTemporaryIncapacity
open Catalog

def paragraph6 : List String := ["ור'", "יוחנן", "נמי", "לידמיה", "לישן", "ישן", "לא", "מחוסר", "מעשה", "האי", "מחוסר", "מעשה"]
def paragraph7 : List String := ["ור\"ל", "נמי", "נידמייה", "לשוטה", "שוטה", "לא", "סמיה", "בידן", "האי", "סמיה", "בידן", "בישרא", "סומקא", "אגומרי", "וחמרא", "מרקא"]

def words : List String := paragraph6 ++ paragraph7
abbrev sleepLike (actionNeeded : Bool) := !actionNeeded
abbrev otherLike (remedyAvailable : Bool) := !remedyAvailable

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 2 = ["ור'", "יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 12).take 1 = ["ור\"ל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 5).take 7 = ["ישן", "לא", "מחוסר", "מעשה", "האי", "מחוסר", "מעשה"] ∧
     (words.drop 16).take 7 = ["שוטה", "לא", "סמיה", "בידן", "האי", "סמיה", "בידן"]) ∧
    (sleepLike true = false ∧ otherLike true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a r : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 9).take 3 = ["האי", "מחוסר", "מעשה"] ∧
     (words.drop 20).take 3 = ["האי", "סמיה", "בידן"]) ∧
    ((sleepLike a = false ∧ otherLike r = false) ↔ a = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases r <;> decide

end Talmud.TwoAnalogiesForTemporaryIncapacity
