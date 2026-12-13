import VerifiedTalmud.Catalog

namespace Talmud.EmissionLadder
open Catalog
set_option autoImplicit false

def grade (p : Person) (n : Nat) (i o : Prop) := p=«rebbi-simai» ∧ (i ↔ n≥2) ∧ (o ↔ n≥3)

theorem separate (n : Nat) (i o : Prop) (x : grade «rebbi-simai» n i o) : (o → i) ∧ (i ∧ ¬o ↔ n=2) := by
  unfold grade at *
  grind

theorem transition (n : Nat) (i j o r : Prop) (x : grade «rebbi-simai» n i o) (y : grade «rebbi-simai» (n+1) j r) : (¬i ∧ j → ¬r) ∧ (¬o ∧ r → i) := by
  unfold grade at *
  grind

end Talmud.EmissionLadder
