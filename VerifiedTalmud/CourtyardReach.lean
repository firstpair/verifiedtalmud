import VerifiedTalmud.Catalog

namespace Talmud.CourtyardReach
open Catalog
set_option autoImplicit false

def eligible (p : Person) (a k g : Prop) := p=«rabbi-yose-b-chanina» ∧ (a ∧ ¬k → g) ∧ (a ∧ k → g) ∧ (¬a → ¬g)

theorem contrast (a k g : Prop) (x : eligible «rabbi-yose-b-chanina» a k g) : (g ↔ a) ∧ eligible «rabbi-yose-b-chanina» a (¬k) g := by
  unfold eligible at *
  by_cases k
  · grind
  · grind

theorem exclude (a k g : Prop) (x : eligible «rabbi-yose-b-chanina» a k g) (h : ¬g) : ¬a ∧ ¬eligible «rabbi-yose-b-chanina» a True True := by
  have ha := mt (contrast a k g x).1.mpr h
  unfold eligible
  grind

end Talmud.CourtyardReach
