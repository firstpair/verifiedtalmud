import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.OmerUnits
open Catalog

/- SOURCE: Menachot 66a:16.
MODELING: Compare Abaye’s dual measure with Amemar’s practice by modeling a correct total alongside an optional weekly decomposition. Use ordinary division into complete seven-day weeks and remaining days. -/

def dual (p : Person) (days : Nat) (weeks : Nat) (remainder : Nat) := p=abaye ∧ days=7*weeks+remainder ∧ remainder<7

def attribution16 : List String := ["גופא", "אמר", "אביי", "מצוה", "למימני", "יומי", "ומצוה", "למימני", "שבועי", "רבנן", "דבי", "רב", "אשי", "מנו", "יומי", "ומנו", "שבועי", "אמימר", "מני", "יומי", "ולא", "מני", "שבועי", "אמר", "זכר", "למקדש", "הוא:"]

def participant (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((attribution16.drop 10).take 3 = ["דבי", "רב", "אשי"]) else
  if p = «amemar» then decide ((attribution16.drop 17).take 1 = ["אמימר"]) else
  false

theorem uniqueDecomposition (days : Nat) (weeks : Nat) (remainder : Nat) : (participant «rav-ashi» = true ∧
     participant «amemar» = true) ∧
    (dual abaye days weeks remainder → ∀ a b : Nat, dual abaye days a b → a=weeks ∧ b=remainder) := by
  refine ⟨by decide, ?_⟩
  unfold dual at *
  grind

theorem weeklyTransition (days : Nat) (weeks : Nat) (remainder : Nat) : (participant «rav-ashi» = true ∧
     participant «amemar» = true) ∧
    (dual abaye days weeks remainder → ∀ w r : Nat, dual abaye (days+1) w r → (weeks<w ↔ remainder=6)) := by
  refine ⟨by decide, ?_⟩
  unfold dual at *
  grind

end Talmud.OmerUnits
