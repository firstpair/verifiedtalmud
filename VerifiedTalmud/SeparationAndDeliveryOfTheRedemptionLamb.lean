import VerifiedTalmud.Catalog
/-! 11b:10–11. Restrict ownership to the priest’s title to the redemption lamb under the two readings. Use delivery to distinguish the two locations in the discussion. -/
namespace Talmud.SeparationAndDeliveryOfTheRedemptionLamb
open Catalog

def paragraph10 : List String := ["ואם", "מת", "נהנים", "בו:", "דמית", "היכא", "אילימא", "דמית", "בי", "כהן", "ונהנה", "בו", "כהן", "פשיטא", "ממונא", "דידיה", "הוא", "אלא", "דמית", "בי", "בעלים", "ונהנה", "בו", "כהן", "הא", "נמי", "פשיטא"]
def paragraph11 : List String := ["סד\"א", "כל", "כמה", "דלא", "מטא", "לידיה", "לא", "זכה", "ביה", "קמ\"ל", "דמעידנא", "דאפרשיה", "ברשותיה", "דכהן", "קאי:"]

def words : List String := paragraph10 ++ paragraph11
abbrev atSeparation (setApart _delivered : Bool) := setApart
abbrev atDelivery (setApart delivered : Bool) := setApart && delivered

theorem textualCase (s d : Bool) :
    ((words.drop 27).take 9 = ["סד\"א", "כל", "כמה", "דלא", "מטא", "לידיה", "לא", "זכה", "ביה"] ∧
     (words.drop 37).take 5 = ["דמעידנא", "דאפרשיה", "ברשותיה", "דכהן", "קאי:"]) ∧
    (atSeparation s d ≠ atDelivery s d ↔ s = true ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases d <;> decide

theorem consequence (d : Bool) :
    ((words.drop 18).take 6 = ["דמית", "בי", "בעלים", "ונהנה", "בו", "כהן"] ∧
     (words.drop 37).take 5 = ["דמעידנא", "דאפרשיה", "ברשותיה", "דכהן", "קאי:"]) ∧
    (atSeparation true d = true ∧ atSeparation true d = atSeparation true (!d)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.SeparationAndDeliveryOfTheRedemptionLamb
