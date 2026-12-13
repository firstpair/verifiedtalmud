import VerifiedTalmud.Catalog

namespace Talmud.DocumentDelay
open Catalog

/- SOURCE: Gittin 22b:1–5.
MODELING: Compare the amoraim on the erasable medium. In divorce cases compare immediate testimony with a delay through ten days. For other deeds use only the separate medium test. Do not infer a ten-day ceiling. -/

def accepts (p : Person) (divorce : Prop) (delay : Nat) :=
 (p=«rabbi-elazar-b-pedat» ∧ (divorce ∧ delay=0)) ∨ (p=«rabbi-yochanan-b-napacha» ∧ (True))

theorem contrast (divorce : Prop) (delay : Nat) : delay≤10 → (accepts «rabbi-yochanan-b-napacha» divorce delay ∧ ¬accepts «rabbi-elazar-b-pedat» divorce delay ↔ ¬divorce ∨ 0<delay) := by
  have ne : «rabbi-elazar-b-pedat» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold accepts; grind

theorem intersection (divorce : Prop) (delay : Nat) : divorce → (accepts «rabbi-elazar-b-pedat» divorce delay ∧ accepts «rabbi-yochanan-b-napacha» divorce delay ↔ delay=0) := by
  have ne : «rabbi-elazar-b-pedat» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold accepts; grind

end Talmud.DocumentDelay
