import VerifiedTalmud.Catalog

namespace Talmud.CaravanFigs
open Catalog
set_option autoImplicit false

def opposed (p : Person) (q : Person) (c s : Prop) := p=«rabbi-chiyya» ∧ q=«rabbi-shimon-b-rabbi» ∧ (c ↔ ¬s)

theorem resolve (c s : Prop) (x : opposed «rabbi-chiyya» «rabbi-shimon-b-rabbi» c s) (y : ¬c) : s ∧ ¬(s ↔ c) := by
  have distinct : «rabbi-chiyya» ≠ «rabbi-shimon-b-rabbi» := by decide
  unfold opposed at *
  grind

theorem ambiguity (c s : Prop) (x : opposed «rabbi-chiyya» «rabbi-shimon-b-rabbi» c s) : opposed «rabbi-chiyya» «rabbi-shimon-b-rabbi» s c ∧ ¬ opposed «rabbi-chiyya» «rabbi-shimon-b-rabbi» c c := by
  have distinct : «rabbi-chiyya» ≠ «rabbi-shimon-b-rabbi» := by decide
  unfold opposed at *
  grind

end Talmud.CaravanFigs
