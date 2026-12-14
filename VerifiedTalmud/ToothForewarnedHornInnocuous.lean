import VerifiedTalmud.Catalog
/-! 15b:20–21. Five: goring, pushing, biting, crouching and kicking; for these its owner pays half the damage. The model adds one for each act listed. The flags mark damage by the tooth and food fit for the animal. The tooth is forewarned for eating what is fit for it, and its owner pays in full. -/
namespace Talmud.ToothForewarnedHornInnocuous
open Catalog

def paragraph20 : List String := ["הבהמה", "אינה", "מועדת", "לא", "ליגח", "ולא", "ליגוף", "ולא", "לשוך", "ולא", "לרבוץ", "ולא", "לבעוט"]
def paragraph21 : List String := ["השן", "מועדת", "לאכול", "את", "הראוי", "לה", "הרגל", "מועדת", "לשבור", "בדרך", "הילוכה", "ושור", "המועד", "ושור", "המזיק", "ברשות", "הניזק", "והאדם"]

def words : List String := paragraph20 ++ paragraph21
abbrev innocuousActs (gore push bite crouch kick : Nat) : Nat := gore + push + bite + crouch + kick
abbrev fullDamage (tooth fitFood : Bool) := tooth && fitFood

theorem textualCase (n : Nat) :
    ((words.drop 3).take 10 = ["לא", "ליגח", "ולא", "ליגוף", "ולא", "לשוך", "ולא", "לרבוץ", "ולא", "לבעוט"]) ∧
    (innocuousActs 1 1 1 1 1 = 5 ∧ innocuousActs 1 1 1 1 n = 4 + n) := by
  refine ⟨by decide, ?_⟩
  unfold innocuousActs
  omega

theorem consequence (t : Bool) :
    ((words.drop 13).take 6 = ["השן", "מועדת", "לאכול", "את", "הראוי", "לה"]) ∧
    (fullDamage true true = true ∧ fullDamage t false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.ToothForewarnedHornInnocuous
