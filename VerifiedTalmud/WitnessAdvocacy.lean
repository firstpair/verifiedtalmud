import VerifiedTalmud.Catalog

namespace Talmud.WitnessAdvocacy
open Catalog
set_option autoImplicit false

def advocacy (p : Person) (a d : Prop) := (p=«rabbi-yose-b-yehudah» ∧ a ∧ ¬d) ∨ (p=«rabbi-shimon-b-lakish» ∧ ¬a ∧ ¬d)

theorem conviction (a d : Prop) (x : advocacy «rabbi-yose-b-yehudah» a d ∨ advocacy «rabbi-shimon-b-lakish» a d) : ¬d ∧ (a ↔ advocacy «rabbi-yose-b-yehudah» a d) := by
  have distinct : «rabbi-yose-b-yehudah» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold advocacy at *
  grind

theorem outside (a d : Prop) : (¬advocacy «rabbi-yose-b-yehudah» a d ∧ ¬advocacy «rabbi-shimon-b-lakish» a d) ↔ d := by
  have distinct : «rabbi-yose-b-yehudah» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold advocacy at *
  grind

end Talmud.WitnessAdvocacy
