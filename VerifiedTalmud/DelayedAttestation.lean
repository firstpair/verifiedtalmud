import VerifiedTalmud.Catalog

namespace Talmud.DelayedAttestation
open Catalog
set_option autoImplicit false

def sequence (p : Person) (d l a : Nat) := p=«rav-yosef-b-chiyya» ∧ d<l ∧ l<a

theorem gap (d l a : Nat) (x : sequence «rav-yosef-b-chiyya» d l a) : d+2≤a ∧ 0<l-d ∧ 0<a-l := by
  unfold sequence at *
  grind

theorem delay (d l a k : Nat) (x : sequence «rav-yosef-b-chiyya» d l a) : sequence «rav-yosef-b-chiyya» d (l+k) a ↔ k<a-l := by
  unfold sequence at *
  grind

end Talmud.DelayedAttestation
