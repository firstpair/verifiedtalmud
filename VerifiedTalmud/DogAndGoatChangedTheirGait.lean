import VerifiedTalmud.Catalog
/-! 22a:1. The animals changed their usual manner of moving, so the owner pays half damages: for a damage of one hundred, fifty. He is exempt from full damages and liable for half, so two half-payments never exceed the damage. -/
namespace Talmud.DogAndGoatChangedTheirGait
open Catalog

def words : List String := ["והתניא", "הכלב", "והגדי", "שדלגו", "בין", "מלמעלה", "למטה", "בין", "מלמטה", "למעלה", "פטורין", "תרגמא", "רב", "פפא", "דאפיך", "מיפך", "כלבא", "בזקירא", "וגדיא", "בסריכא", "אי", "הכי", "אמאי", "פטורים", "פטור", "מנזק", "שלם", "וחייבין", "בחצי", "נזק:"]

abbrev halfDamage (damage : Nat) : Nat := damage / 2

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 13).take 3 = ["פפא", "דאפיך", "מיפך"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 14).take 6 = ["דאפיך", "מיפך", "כלבא", "בזקירא", "וגדיא", "בסריכא"]) ∧
    (halfDamage 100 = 50) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Nat) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 24).take 6 = ["פטור", "מנזק", "שלם", "וחייבין", "בחצי", "נזק:"]) ∧
    (halfDamage d + halfDamage d ≤ d) := by
  refine ⟨by decide, ?_⟩
  unfold halfDamage
  omega

end Talmud.DogAndGoatChangedTheirGait
