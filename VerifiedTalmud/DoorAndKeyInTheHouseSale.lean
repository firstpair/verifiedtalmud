import VerifiedTalmud.Catalog
/-! 65b:1. The closing words complete the list from 65a. Check each of the eight listed components, counting the two kinds of mortar separately. An ordinary sale includes the door alone of this pair. The express contents clause transfers both. -/
namespace Talmud.DoorAndKeyInTheHouseSale
open Catalog

def words : List String := ["הרי", "כולן", "מכורין:"]
def context65ap11 : List String := ["מתני׳", "המוכר", "את", "הבית", "מכר", "את", "הדלת", "אבל", "לא", "את", "המפתח", "מכר", "את", "המכתשת", "קבועה", "אבל", "לא", "את", "המיטלטלת", "מכר", "את", "האיצטרוביל", "אבל", "לא", "את", "הקלת", "ולא", "את", "התנור", "ולא", "את", "הכירים", "בזמן", "שאמר", "לו", "הוא", "וכל", "מה", "שבתוכו"]


inductive Fitting where
  | door | key | fixedMortar | looseMortar | base | basket | oven | stove
  deriving DecidableEq
def standard : Fitting → Bool
  | .door | .fixedMortar | .base => true
  | _ => false
def transfer (contents : Bool) (x : Fitting) := contents || standard x

theorem inclusive (x : Fitting) :
    ((context65ap11.drop 1).take 10 = ["המוכר", "את", "הבית", "מכר", "את", "הדלת", "אבל", "לא", "את", "המפתח"] ∧
     (context65ap11.drop 32).take 7 = ["בזמן", "שאמר", "לו", "הוא", "וכל", "מה", "שבתוכו"] ∧
     (words.drop 0).take 3 = ["הרי", "כולן", "מכורין:"]) ∧
    (transfer true x = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem defaultPair (allItems : Bool) :
    ((context65ap11.drop 1).take 10 = ["המוכר", "את", "הבית", "מכר", "את", "הדלת", "אבל", "לא", "את", "המפתח"] ∧
     (words.drop 1).take 2 = ["כולן", "מכורין:"]) ∧
    ((transfer allItems .door = transfer allItems .key ↔ allItems = true)) := by
  refine ⟨by decide, ?_⟩
  cases allItems <;> decide

end Talmud.DoorAndKeyInTheHouseSale
