import VerifiedTalmud.Catalog

namespace Talmud.AfterWine
open Catalog
set_option autoImplicit false

def wine (p : Person) (w r : Nat) (f : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (w<r ∨ w=r ∧ f)

theorem dispute (w r : Nat) (f : Prop) : (wine «rabbi-yehudah-b-ilai» w r f ∧ ¬(w<r)) ↔ w=r ∧ f := by
  unfold wine at *
  grind

theorem surplus (w r : Nat) (h : w≤r) : (wine «rabbi-yehudah-b-ilai» w r False ↔ r-w>0) ∧ wine «rabbi-yehudah-b-ilai» w r True := by
  unfold wine at *
  grind

end Talmud.AfterWine
