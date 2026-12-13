import VerifiedTalmud.Catalog

namespace Talmud.StudyRanking
open Catalog
set_option autoImplicit false

def argument (p : Person) (s d : Prop) := p=«rabbi-nehemiyah» ∧ (s → d) ∧ (¬s → ¬d)

theorem infer (s d : Prop) (h : argument «rabbi-nehemiyah» s d) : (d ↔ s) ∧ ¬argument «rabbi-nehemiyah» (¬s) d := by
  unfold argument at *
  by_cases s <;> grind

theorem constant (s : Prop) : ¬∃ d, argument «rabbi-nehemiyah» s d ∧ argument «rabbi-nehemiyah» (¬s) d := by
  unfold argument at *
  by_cases s <;> grind

end Talmud.StudyRanking
