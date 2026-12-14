import VerifiedTalmud.Catalog

namespace Talmud.PsalmsAgainstChronology
open Catalog
set_option autoImplicit false

def answer (p : Person) (c a j : Prop) := p=«rabbi-abahu» ∧ (¬c ∧ (¬j → c) ∧ (j → a))

theorem forced (c a j : Prop) (x : answer «rabbi-abahu» c a j) : j ∧ a := by
  unfold answer at *
  grind

theorem objection (c a j : Prop) (x : answer «rabbi-abahu» c a j) (k : Prop) (h : k → ¬a) : ¬k ∧ ¬c := by
  unfold answer at *
  grind

end Talmud.PsalmsAgainstChronology
