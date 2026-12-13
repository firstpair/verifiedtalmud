import VerifiedTalmud.Catalog

namespace Talmud.OrdinationLayers
open Catalog
set_option autoImplicit false

def ordination (p : Person) (b t n : Nat) := p=«king-david» ∧ (b=30000 ∧ t=b+b ∧ n=b+t)

theorem account (b t n : Nat) (h : ordination «king-david» b t n) : n=90000 ∧ t=2*b ∧ n-t=b := by
  unfold ordination at *
  grind

theorem exclusion (b t n x : Nat) (h : ordination «king-david» b t n) (k : n<x) : x≥90001 ∧ ¬ordination «king-david» b t x := by
  unfold ordination at *
  grind

end Talmud.OrdinationLayers
