import VerifiedTalmud.Catalog

namespace Talmud.DelayedIntent
open Catalog

/- SOURCE: Jerusalem Talmud Yoma 6:6:8.
MODELING: Use Eleazar’s three next-day intentions. Flesh denotes the disposal case alone. The other flags denote the two counted service intentions. -/

def reading (p : Person) (blood : Prop) (portions : Prop) (flesh : Prop) (invalid : Prop) := p=«rabbi-elazar-b-pedat» ∧ ((blood ∨ portions) → invalid) ∧ (flesh → ¬invalid)

theorem necessaryExclusion (blood : Prop) (portions : Prop) (flesh : Prop) (invalid : Prop) : reading «rabbi-elazar-b-pedat» blood portions flesh invalid → flesh → ¬blood ∧ ¬portions := by
  unfold reading at *
  grind

theorem recoveringTheClass (blood : Prop) (portions : Prop) (flesh : Prop) (invalid : Prop) : reading «rabbi-elazar-b-pedat» blood portions flesh invalid → blood ∨ portions ∨ flesh → (invalid ↔ blood ∨ portions) := by
  unfold reading at *
  grind

end Talmud.DelayedIntent
