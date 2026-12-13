import VerifiedTalmud.Catalog

namespace Talmud.SownBarrier
open Catalog
set_option autoImplicit false

def rootProof (p : Person) (d m : Prop) := p=«rav-zera» ∧ (d ∧ ¬m)

theorem narrow (d m : Prop) (x : rootProof «rav-zera» d m) : ¬(d → m) ∧ ¬(d ↔ m) := by
  unfold rootProof at *
  grind

theorem fence (d m : Prop) (x : rootProof «rav-zera» d m) (s : Prop) (h : s → m) : ¬s ∧ ¬(d → s) := by
  unfold rootProof at *
  grind

end Talmud.SownBarrier
