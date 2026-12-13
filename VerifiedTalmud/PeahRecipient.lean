import VerifiedTalmud.Catalog

namespace Talmud.PeahRecipient
open Catalog
set_option autoImplicit false

def outcome (p : Person) (n x : Nat) := p=«rabbi-eliezer-b-hyrcanus» ∧ (x=n)

theorem coincide (n f x : Nat) (h : outcome «rabbi-eliezer-b-hyrcanus» n x) : (x=f ↔ n=f) ∧ (x≠f ↔ n≠f) := by
  unfold outcome at *
  grind

theorem reorder (n f g y : Nat) (h : outcome «rabbi-eliezer-b-hyrcanus» n y) (x : f≠g) (k : n=f ∨ n=g) : (y=f ↔ y≠g) ∧ (y=g ↔ y≠f) := by
  unfold outcome at *
  grind

end Talmud.PeahRecipient
