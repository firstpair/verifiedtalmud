import VerifiedTalmud.Catalog

namespace Talmud.PublicRolling
open Catalog
set_option autoImplicit false

/- Competing explanations for the order restriction, treating a
   short skip as free of the proposed public-rolling impediment. -/
def rolling (via : Person) (publicRoll : Prop) :=
  via = «rabbi-shimon-b-lakish» ∧ ¬publicRoll

def ordered (regular prescribed : Prop) := regular ∨ prescribed

theorem short_skip (r : Prop) :
    rolling «rabbi-shimon-b-lakish» r ∧ ¬ordered False False ↔ ¬r := by
  simp [rolling,ordered]

theorem fixed_sequence (r : Prop) :
    ordered False True ∧ ¬rolling «rabbi-shimon-b-lakish» r ↔ r := by
  simp [rolling,ordered]

theorem unseen (r : Prop) :
    (∀ normal special : Prop, ordered normal special →
      rolling «rabbi-shimon-b-lakish» r) ↔ ¬r := by
  constructor
  · exact fun h => (h True False (.inl trivial)).2
  · exact fun h _ _ _ => ⟨rfl,h⟩

end Talmud.PublicRolling
