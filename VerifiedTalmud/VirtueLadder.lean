import VerifiedTalmud.Catalog

namespace Talmud.VirtueLadder
open Catalog
set_option autoImplicit false

def progress (p : Person) (a c q h f r : Prop) := p=«rabbi-pinchas-b-yair» ∧ ((a → c) ∧ (c → q) ∧ (q → h) ∧ (h → f) ∧ (f → r))

theorem transitive (a c q h f r : Prop) (x : progress «rabbi-pinchas-b-yair» a c q h f r) (y : a) : h ∧ r := by
  unfold progress at *
  grind

theorem boundary (a c q h f r : Prop) (x : progress «rabbi-pinchas-b-yair» a c q h f r) (y : ¬f) : ¬a ∧ ¬q ∧ progress «rabbi-pinchas-b-yair» a c q h f True := by
  unfold progress at *
  grind

end Talmud.VirtueLadder
