import VerifiedTalmud.Catalog

namespace Talmud.CouchSequence
open Catalog
set_option autoImplicit false

def due (p : Person) (g c t : Nat) := g≤c ∧ (p=«rabbi-eliezer-b-hyrcanus» ∧ g≤t ∨ p=«rabbi-yehoshua-b-hananyah» ∧ c≤t)

theorem interval (g c t : Nat) : (due «rabbi-eliezer-b-hyrcanus» g c t ∧ ¬due «rabbi-yehoshua-b-hananyah» g c t) ↔ g≤t ∧ t<c := by
  have distinct : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-yehoshua-b-hananyah» := by decide
  unfold due at *
  grind

theorem agreement (g c : Nat) (x : g≤c) : (due «rabbi-eliezer-b-hyrcanus» g c g ↔ due «rabbi-yehoshua-b-hananyah» g c g) ↔ g=c := by
  have distinct : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-yehoshua-b-hananyah» := by decide
  unfold due at *
  grind

end Talmud.CouchSequence
