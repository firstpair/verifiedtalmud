import VerifiedTalmud.Catalog

namespace Talmud.TeachingOmission
open Catalog
set_option autoImplicit false

def teaching (p : Person) (c t e : Prop) := p=«rabbi-meir» ∧ ((e ↔ c ∧ ¬t))

theorem distinct (c t e : Prop) (x : teaching «rabbi-meir» c t e) : (c ∧ ¬e ↔ c ∧ t) ∧ (¬c → ¬e) := by
  unfold teaching at *
  grind

theorem contrast (c t e : Prop) (x : teaching «rabbi-meir» c t e) : (e → ¬(¬c)) ∧ (¬c → teaching «rabbi-meir» c (¬t) e) := by
  unfold teaching at *
  grind

end Talmud.TeachingOmission
