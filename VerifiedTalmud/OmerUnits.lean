import VerifiedTalmud.Catalog

namespace Talmud.OmerUnits
open Catalog

/- SOURCE: Menachot 66a:16.
MODELING: Compare Abaye’s dual measure with Amemar’s practice by modeling a correct total alongside an optional weekly decomposition. Use ordinary division into complete seven-day weeks and remaining days. -/

def dual (p : Person) (days : Nat) (weeks : Nat) (remainder : Nat) := p=abaye ∧ days=7*weeks+remainder ∧ remainder<7

theorem uniqueDecomposition (days : Nat) (weeks : Nat) (remainder : Nat) : dual abaye days weeks remainder → ∀ a b : Nat, dual abaye days a b → a=weeks ∧ b=remainder := by
  unfold dual at *
  grind

theorem weeklyTransition (days : Nat) (weeks : Nat) (remainder : Nat) : dual abaye days weeks remainder → ∀ w r : Nat, dual abaye (days+1) w r → (weeks<w ↔ remainder=6) := by
  unfold dual at *
  grind

end Talmud.OmerUnits
