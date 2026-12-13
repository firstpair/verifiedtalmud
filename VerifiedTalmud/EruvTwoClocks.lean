import VerifiedTalmud.Catalog

namespace Talmud.EruvTwoClocks
open Catalog
set_option autoImplicit false

def timing (p : Person) (a f b : Nat) := p=«rabbah-b-nachmani» ∧ (a=b ∧ f<b)

theorem priorFit (a f b : Nat) (h : timing «rabbah-b-nachmani» a f b) : f<a ∧ ¬timing «rabbah-b-nachmani» a a b := by
  unfold timing at *
  grind

theorem distinguish (a f b : Nat) (x : timing «rabbah-b-nachmani» a f b) : timing «rabbah-b-nachmani» a f a ∧ ¬timing «rabbah-b-nachmani» f f b := by
  unfold timing at *
  grind

end Talmud.EruvTwoClocks
