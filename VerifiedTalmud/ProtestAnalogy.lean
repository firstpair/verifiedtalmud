import VerifiedTalmud.Catalog

namespace Talmud.ProtestAnalogy
open Catalog

/- SOURCE: Bava Batra 28b:4–5.
MODELING: Avira’s objection tests transferring the presence requirement from the ox case to a property protest. Allow the response to rely on indirect notification. Treat a working chain as a stipulated premise rather than guaranteed delivery. -/

def sufficient (argument : Option Person) (direct chain : Prop) :=
  direct ∨ (argument=none ∧ chain)

theorem gap (d c : Prop) : (sufficient none d c ∧ ¬sufficient (some «rav-avira») d c) ↔ c ∧ ¬d := by
  unfold sufficient at *
  grind

theorem equivalent (d c : Nat → Prop) : (∀ i, sufficient none (d i) (c i) ↔ sufficient (some «rav-avira») (d i) (c i)) ↔ ∀ i, c i → d i := by
  unfold sufficient
  constructor <;> intro h i <;> specialize h i <;> grind

end Talmud.ProtestAnalogy
