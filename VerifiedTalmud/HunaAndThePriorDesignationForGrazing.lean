import VerifiedTalmud.Catalog
/-! 5b:13–14. Take the designation for grazing as a prior condition in the unstated-intent case. Postponing it changes fulfillment of that condition exactly when the delay reaches or passes slaughter after an originally timely designation. The earlier assignment can qualify while the later one fails precisely at times after the first and no later than the second. -/
namespace Talmud.HunaAndThePriorDesignationForGrazing
open Catalog

def paragraph13 : List String := ["ואלא", "הוא", "למה", "לי", "לכדרב", "הונא", "אמר", "רב", "דאמר", "רב", "הונא", "אמר", "רב", "אשם", "שניתק", "לרעיה", "ושחטו", "סתם", "כשר"]
def paragraph14 : List String := ["ניתק", "אין", "לא", "ניתק", "לא", "מאי", "טעמא", "אמר", "קרא", "הוא", "בהווייתו", "יהא"]

def words : List String := paragraph13 ++ paragraph14
def prior (assignment slaughter : Nat) := assignment < slaughter

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 9).take 2 = ["רב", "הונא"]) else
  if p = «rav» then decide ((words.drop 11).take 3 = ["אמר", "רב", "אשם"]) else
  false

theorem textualCase (a s d : Nat) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     (words.drop 13).take 6 = ["אשם", "שניתק", "לרעיה", "ושחטו", "סתם", "כשר"] ∧
     (words.drop 19).take 5 = ["ניתק", "אין", "לא", "ניתק", "לא"]) ∧
    ((prior a s ∧ ¬ prior (a+d) s) ↔ a < s ∧ s-a ≤ d) := by
  refine ⟨by decide, ?_⟩
  unfold prior
  omega

theorem consequence (x t y : Nat) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     (words.drop 19).take 5 = ["ניתק", "אין", "לא", "ניתק", "לא"] ∧
     (words.drop 28).take 3 = ["הוא", "בהווייתו", "יהא"]) ∧
    (¬ (prior x t ↔ prior y t) ↔ (x < t ∧ t ≤ y) ∨ (y < t ∧ t ≤ x)) := by
  refine ⟨by decide, ?_⟩
  unfold prior
  omega

end Talmud.HunaAndThePriorDesignationForGrazing
