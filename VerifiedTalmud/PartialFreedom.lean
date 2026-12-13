import VerifiedTalmud.Catalog

namespace Talmud.PartialFreedom
open Catalog
set_option autoImplicit false

def shares (p : Person) (t b f : Nat) := p=«rav-hanina-b-ketina» ∧ (b+f=t ∧ b=f ∧ 0<t)

theorem mixed (t b f : Nat) (x : shares «rav-hanina-b-ketina» t b f) : 0<b ∧ 0<f ∧ b<t ∧ f<t := by
  unfold shares at *
  grind

theorem remaining (t b f k : Nat) (x : shares «rav-hanina-b-ketina» t b f) (y : k≤b) : f+k=t ↔ k=b := by
  unfold shares at *
  grind

end Talmud.PartialFreedom
