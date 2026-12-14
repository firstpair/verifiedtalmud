import VerifiedTalmud.Catalog
/-! 48a:9–10. A man whose organ was perforated is unfit because his semen leaks; if it was sealed he is fit because he can father children. The first flag says it was perforated, the second that it was sealed. A membrane that grew over a wound in the lung is not a seal. The first flag says the hole is sealed, the second that the seal grew from a wound. -/
namespace Talmud.SealedPerforationRestoresFitness
open Catalog

def paragraph9 : List String := ["דהא", "תניא", "ניקב", "פסול", "מפני", "שהוא", "שותת", "נסתם", "כשר", "מפני", "שהוא", "מוליד", "וזהו", "פסול", "שחוזר", "להכשירו", "וזהו", "למעוטי", "מאי", "לאו", "למעוטי", "כה\"ג"]
def paragraph10 : List String := ["לא", "למעוטי", "קרום", "שעלה", "מחמת", "מכה", "בריאה", "דאינו", "קרום"]

def words : List String := paragraph9 ++ paragraph10
abbrev fitAfter (punctured sealed : Bool) : Bool := !punctured || sealed
abbrev sealCounts (sealed fromWound : Bool) : Bool := sealed && !fromWound

theorem textualCase (p : Bool) :
    ((words.drop 2).take 10 = ["ניקב", "פסול", "מפני", "שהוא", "שותת", "נסתם", "כשר", "מפני", "שהוא", "מוליד"]) ∧
    (fitAfter true false = false ∧ fitAfter p true = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (s : Bool) :
    ((words.drop 22).take 9 = ["לא", "למעוטי", "קרום", "שעלה", "מחמת", "מכה", "בריאה", "דאינו", "קרום"]) ∧
    (sealCounts true false = true ∧ sealCounts s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SealedPerforationRestoresFitness
