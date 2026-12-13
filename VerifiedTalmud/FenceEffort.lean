import VerifiedTalmud.Catalog

namespace Talmud.FenceEffort
open Catalog
set_option autoImplicit false

def finish (p : Person) (h k : Nat) (e d : Prop) := p=«shmuel-(amora)» ∧ h+k=10 ∧ e ∧ d

theorem unique (h k l : Nat) (e d : Prop) (a : finish «shmuel-(amora)» h k e d) (b : finish «shmuel-(amora)» h l e d) : k=l ∧ k=10-h := by
  unfold finish at *
  grind

theorem positive (h k : Nat) (e d : Prop) (a : finish «shmuel-(amora)» h k e d) : (0<k ↔ h<10) ∧ ¬finish «shmuel-(amora)» h k e (¬d) := by
  unfold finish at *
  grind

end Talmud.FenceEffort
