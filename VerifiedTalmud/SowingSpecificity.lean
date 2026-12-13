import VerifiedTalmud.Catalog

namespace Talmud.SowingSpecificity
open Catalog
set_option autoImplicit false

def counts (p : Person) (g s : Prop) (n : Nat) := p=«rav-zera» ∧ ((g ∧ s ∧ n=2) ∨ ((g ↔ ¬s) ∧ n=1) ∨ (¬g ∧ ¬s ∧ n=0))

theorem oneCount (g s : Prop) (a : counts «rav-zera» g s 1) (h : g) : ¬s ∧ ¬ counts «rav-zera» g s 2 := by
  unfold counts at *
  grind

theorem retention (s : Prop) (m n : Nat) (x : counts «rav-zera» False s m) (y : counts «rav-zera» True s n) (h : s) : m+1=n ∧ n=2 ∧ ¬ counts «rav-zera» True s m := by
  unfold counts at *
  grind

end Talmud.SowingSpecificity
