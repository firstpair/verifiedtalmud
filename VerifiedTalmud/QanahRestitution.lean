import VerifiedTalmud.Catalog

namespace Talmud.QanahRestitution
open Catalog
set_option autoImplicit false

def returnSum (p : Person) (h a b : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (h+h=a ∧ b=a)

theorem difference (h a b : Nat) (x : returnSum «rabbi-yochanan-b-napacha» h a b) : b-h=h ∧ (h<b ↔ 0<a) := by
  unfold returnSum at *
  grind

theorem partialSum (h a b k : Nat) (x : returnSum «rabbi-yochanan-b-napacha» h a b) (q : k<h) : h+k<b ∧ b-(h+k)=h-k := by
  unfold returnSum at *
  grind

end Talmud.QanahRestitution
