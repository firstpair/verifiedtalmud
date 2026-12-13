import VerifiedTalmud.Catalog

namespace Talmud.ArgumentSkill
open Catalog
set_option autoImplicit false

def evidence (p : Person) (a b t : Prop) := p=«rabbi-aha-b-rabbi-hanina» ∧ ((t → a) ∧ (¬t → b))

theorem ambiguity (a b : Prop) : (evidence «rabbi-aha-b-rabbi-hanina» a b True ∧ evidence «rabbi-aha-b-rabbi-hanina» a b False) ↔ a ∧ b := by
  unfold evidence at *
  grind

theorem uniqueSide (a b t : Prop) (x : evidence «rabbi-aha-b-rabbi-hanina» a b t) (y : ¬(a ∧ b)) : (t ↔ a) ∧ (¬t ↔ b) := by
  unfold evidence at *
  grind

end Talmud.ArgumentSkill
