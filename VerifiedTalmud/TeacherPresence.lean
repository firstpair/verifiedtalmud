import VerifiedTalmud.Catalog

namespace Talmud.TeacherPresence
open Catalog
set_option autoImplicit false

def ruling (p : Person) (t b s : Prop) := p=«rava» ∧ (b ∧ (s ↔ t))

theorem outside (t b s : Prop) (x : ruling «rava» t b s) (y : ¬t) : b ∧ ¬s := by
  unfold ruling at *
  grind

theorem contrast (t b s u v : Prop) (x : ruling «rava» t b s) (y : ruling «rava» (¬t) u v) : (b ↔ u) ∧ (s ↔ ¬v) := by
  unfold ruling at *
  grind

end Talmud.TeacherPresence
