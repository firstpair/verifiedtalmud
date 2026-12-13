import VerifiedTalmud.Catalog

namespace Talmud.SanctuarySymmetry
open Catalog

/- SOURCE: Kiddushin 57b:11–13.
MODELING: Test the analogy transmitted from Meir, holding other factors fixed. Distinguish a symmetric ban on misplaced use from the narrower penalty clause. -/

def analogy (p : Person) (sacred : Prop) (inside : Prop) (barred : Prop) := p=«rabbi-meir» ∧ (barred ↔ ¬(sacred ↔ inside))

def penalty (sacred : Prop) (inside : Prop) (karet : Prop) := karet ↔ sacred ∧ ¬inside

theorem asymmetricCase (sacred : Prop) (inside : Prop) (barred : Prop) (karet : Prop) : analogy «rabbi-meir» sacred inside barred → penalty sacred inside karet → (barred ∧ ¬karet ↔ ¬sacred ∧ inside) := by
  unfold analogy penalty at *
  grind

theorem incompleteProof (sacred : Prop) (inside : Prop) (karet : Prop) : ¬sacred → inside → ¬karet → penalty sacred inside karet ∧ analogy «rabbi-meir» sacred inside True ∧ ¬analogy «rabbi-meir» sacred inside False := by
  unfold analogy penalty at *
  grind

end Talmud.SanctuarySymmetry
