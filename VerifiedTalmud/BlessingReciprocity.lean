import VerifiedTalmud.Catalog

namespace Talmud.BlessingReciprocity
open Catalog
set_option autoImplicit false

def transfer (p : Person) (t a b f : Prop) := p=«rabbi-shmuel-b-nahmani» ∧ ((t → b) ∧ (f → a))

theorem complete (t a b f : Prop) (x : transfer «rabbi-shmuel-b-nahmani» t a b f) (u : t) (v : f) : a ∧ b ∧ (a ↔ t) ∧ (b ↔ f) := by
  unfold transfer at *
  grind

theorem independent (a b : Prop) : (transfer «rabbi-shmuel-b-nahmani» True a b True ↔ a ∧ b) ∧ (transfer «rabbi-shmuel-b-nahmani» False a b True ↔ a) ∧ (transfer «rabbi-shmuel-b-nahmani» True a b False ↔ b) := by
  unfold transfer at *
  grind

end Talmud.BlessingReciprocity
