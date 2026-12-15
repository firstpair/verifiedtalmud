import VerifiedTalmud.Catalog
/-! 14b:20–21. Track the initial sanctification and the further service-vessel stage separately. Include the placement of frankincense as a separate step after the vessel stage. -/
namespace Talmud.TheSecondConsecrationOfTheHandful
open Catalog

def paragraph20 : List String := ["ונותנו", "לתוך", "כלי", "שרת", "ומקדשו", "בכלי", "שרת", "למה", "לי", "הא", "קדשה", "חדא", "זימנא", "מידי", "דהוה", "אדם", "דם", "אע\"ג", "דקדישתיה", "סכין", "בצואר", "בהמה", "הדר", "מקדיש", "ליה", "בכלי", "שרת", "הכא", "נמי", "לא", "שנא"]
def paragraph21 : List String := ["ומלקט", "את", "לבונתה", "ונותנה", "על", "גביו", "דכתיב", "(ויקרא", "ז,", "ג)", "ואת", "כל", "הלבונה", "אשר", "על", "המנחה"]

def words : List String := paragraph20 ++ paragraph21
abbrev stages (prior vessel : Bool) := prior.toNat + vessel.toNat
abbrev complete (prior vessel incense : Bool) := stages prior vessel == 2 && incense

theorem textualCase (v : Bool) :
    ((words.drop 9).take 4 = ["הא", "קדשה", "חדא", "זימנא"] ∧
     (words.drop 22).take 9 = ["הדר", "מקדיש", "ליה", "בכלי", "שרת", "הכא", "נמי", "לא", "שנא"]) ∧
    (stages true v = 2 ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (v i : Bool) :
    ((words.drop 0).take 7 = ["ונותנו", "לתוך", "כלי", "שרת", "ומקדשו", "בכלי", "שרת"] ∧
     (words.drop 31).take 6 = ["ומלקט", "את", "לבונתה", "ונותנה", "על", "גביו"]) ∧
    (complete true v i = false ↔ v = false ∨ i = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases i <;> decide

end Talmud.TheSecondConsecrationOfTheHandful
