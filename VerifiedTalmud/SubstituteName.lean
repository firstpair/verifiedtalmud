import VerifiedTalmud.Catalog

namespace Talmud.SubstituteName
open Catalog
set_option autoImplicit false

def implication (p : Person) (e c m : Prop) := p=«rabbi-meir» ∧ ((e → ¬c) ∧ (m → ¬e → c))

theorem force (e c : Prop) (x : implication «rabbi-meir» e c True) : (c ↔ ¬e) ∧ (e ↔ ¬c) := by
  unfold implication at *
  grind

theorem missing (e c : Prop) : (implication «rabbi-meir» e c False ∧ ¬implication «rabbi-meir» e c True) ↔ ¬e ∧ ¬c := by
  unfold implication at *
  grind

end Talmud.SubstituteName
