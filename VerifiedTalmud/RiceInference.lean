import VerifiedTalmud.Catalog

namespace Talmud.RiceInference
open Catalog
set_option autoImplicit false

def rice (p : Person) (l m : Prop) := p=«rabbi-shimon-b-lakish» ∧ ¬l ∧ ¬m ∨ p=«rabbi-yohanan-b-nuri» ∧ l ∧ m

theorem resolve (l m : Prop) (x : rice «rabbi-shimon-b-lakish» l m ∨ rice «rabbi-yohanan-b-nuri» l m) (v : m) : l ∧ rice «rabbi-yohanan-b-nuri» l m := by
  have distinct : «rabbi-shimon-b-lakish» ≠ «rabbi-yohanan-b-nuri» := by decide
  unfold rice at *
  grind

theorem exclude (l m : Prop) (a : l ↔ ¬m) : ¬rice «rabbi-shimon-b-lakish» l m ∧ ¬rice «rabbi-yohanan-b-nuri» l m := by
  have distinct : «rabbi-shimon-b-lakish» ≠ «rabbi-yohanan-b-nuri» := by decide
  unfold rice at *
  grind

end Talmud.RiceInference
