import VerifiedTalmud.Catalog

namespace Talmud.ObservationSequence
open Catalog
set_option autoImplicit false

def sequence (p : Person) (r s u : Nat) := p=«rabbi-akiva» ∧ (r≤s ∧ s≤u)

theorem prior (r s u : Nat) (h : sequence «rabbi-akiva» r s u) : r≤u ∧ u-r=(s-r)+(u-s) := by
  unfold sequence at *
  grind

theorem insert (r u : Nat) : (∃ s, sequence «rabbi-akiva» r s u) ↔ r≤u := by
 unfold sequence
 constructor
 · rintro ⟨s,_,h,k⟩
   omega
 · intro h
   exact ⟨r,rfl,Nat.le_refl r,h⟩

end Talmud.ObservationSequence
