import VerifiedTalmud.Catalog

namespace Talmud.ConcurrentAnointing
open Catalog
set_option autoImplicit false

def joint (p : Person) (a b : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (a=b)

theorem distinction (a b : Nat) (x : joint «rabbi-yochanan-b-napacha» a b) : ¬a<b ∧ ¬b<a ∧ joint «rabbi-yochanan-b-napacha» b a := by
  unfold joint at *
  grind

theorem delay (a b k : Nat) (x : joint «rabbi-yochanan-b-napacha» a b) : (a<b+k ↔ 0<k) ∧ (joint «rabbi-yochanan-b-napacha» (a+k) (b+k)) := by
  unfold joint at *
  grind

end Talmud.ConcurrentAnointing
