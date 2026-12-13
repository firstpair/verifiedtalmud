import VerifiedTalmud.Catalog

namespace Talmud.TitheDivision
open Catalog
set_option autoImplicit false

def split (p : Person) (n a b : Nat) := p=«rabbi-eliezer-b-hyrcanus» ∧ (a+b=n ∧ 0<a ∧ 0<b)

theorem bounds (n a b : Nat) (h : split «rabbi-eliezer-b-hyrcanus» n a b) : a<n ∧ b<n ∧ 2≤n := by
  unfold split at *
  grind

theorem adjust (n a b c d : Nat) (x : split «rabbi-eliezer-b-hyrcanus» n a b) (y : split «rabbi-eliezer-b-hyrcanus» n c d) : (a<c ↔ d<b) ∧ (c-a=b-d) := by
  unfold split at *
  grind

end Talmud.TitheDivision
