import VerifiedTalmud.Catalog

namespace Talmud.LulavReturn
open Catalog

/- SOURCE: Sukkah 41b:6–8.
MODELING: Track use under the four successive ownership stages, then test the return by Akiva separately. Model a condition requiring return to Gamliel as in the Gemara’s gloss. Rava’s etrog example supplies the logical test, without claiming a separate condition was spoken at each transfer. -/

def owner : Nat → Person
  | 0 => «rabban-gamliel»
  | 1 => «rabbi-yehoshua-b-hananyah»
  | 2 => «rabbi-elazar-b-azaryah»
  | _ => Person.akiva

def satisfied (p : Person) (sender recipient : Person) (returned : Prop) :=
  p = rava ∧ sender = owner 3 ∧ recipient = owner 0 ∧ returned

theorem thirdTransfer (n : Nat) :
    owner n = Person.akiva ↔ 3 ≤ n := by
  have a : «rabban-gamliel» ≠ Person.akiva := by decide
  have b : «rabbi-yehoshua-b-hananyah» ≠ Person.akiva := by decide
  have c : «rabbi-elazar-b-azaryah» ≠ Person.akiva := by decide
  unfold owner
  split <;> grind

theorem original (n : Nat) :
    owner n = «rabban-gamliel» ↔ n = 0 := by
  have a : «rabbi-elazar-b-azaryah» ≠ «rabban-gamliel» := by decide
  have b : «rabbi-yehoshua-b-hananyah» ≠ «rabban-gamliel» := by decide
  have c : Person.akiva ≠ «rabban-gamliel» := by decide
  unfold owner
  split <;> grind

theorem returnPath (i j : Nat) (h : i ≤ 3) (r : Prop) :
    satisfied rava (owner i) (owner j) r ↔ i = 3 ∧ j = 0 ∧ r := by
  change (rava = rava ∧ owner i = Person.akiva ∧ owner j = «rabban-gamliel» ∧ r) ↔ _
  rw [thirdTransfer, original]
  grind

end Talmud.LulavReturn
