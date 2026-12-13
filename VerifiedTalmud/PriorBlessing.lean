import VerifiedTalmud.Catalog

namespace Talmud.PriorBlessing
open Catalog
set_option autoImplicit false

def prior (p : Person) (b a : Nat) := p=«shmuel-(amora)» ∧ b<a

theorem delay (b a k : Nat) (h : prior «shmuel-(amora)» b a) : prior «shmuel-(amora)» (b+k) a ↔ k<a-b := by
  unfold prior at *
  grind

theorem two (b a c d : Nat) (h : prior «shmuel-(amora)» b a) (j : prior «shmuel-(amora)» c d) : prior «shmuel-(amora)» (min b c) (min a d) ∧ prior «shmuel-(amora)» (max b c) (max a d) := by
  unfold prior at *
  grind

end Talmud.PriorBlessing
