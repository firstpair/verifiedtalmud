import VerifiedTalmud.Catalog

namespace Talmud.WagonHeight
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 11:1:4.
MODELING: Use the cart argument as evidence for extending the teaching beyond ten. Leave equality open in both readings. -/

def limited (p : Person) (height : Nat) (applies : Prop) := p=«shmuel-(amora)» ∧ (height<10 → applies) ∧ (height>10 → ¬applies)

def extended (p : Person) (height : Nat) (applies : Prop) := p=«rabbi-elazar-b-pedat» ∧ (height≠10 → applies)

theorem highCart (height : Nat) (applies : Prop) : height>10 → ¬(limited «shmuel-(amora)» height applies ∧ extended «rabbi-elazar-b-pedat» height applies) := by
  unfold limited extended at *
  grind

theorem boundaryFreedom (height : Nat) (applies : Prop) : (limited «shmuel-(amora)» height applies ∧ extended «rabbi-elazar-b-pedat» height applies ∧ ¬applies ↔ height=10 ∧ ¬applies) ∧ (height=10 → limited «shmuel-(amora)» height applies ∧ extended «rabbi-elazar-b-pedat» height applies) := by
  unfold limited extended at *
  grind

end Talmud.WagonHeight
