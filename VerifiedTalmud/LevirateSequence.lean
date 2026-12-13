import VerifiedTalmud.Catalog

namespace Talmud.LevirateSequence
open Catalog
set_option autoImplicit false

def sequence (p : Person) (a b v : Prop) := p=«abaye» ∧ ((v ↔ ¬(a ↔ b)))

theorem switch (a b v : Prop) (x : sequence «abaye» a b v) : (sequence «abaye» a (¬b) (¬v)) ∧ (sequence «abaye» b a v) := by
  unfold sequence at *
  grind

theorem three (a b c : Prop) (x : sequence «abaye» a b True) (y : sequence «abaye» b c True) : sequence «abaye» a c False ∧ (a ↔ c) := by
  unfold sequence at *
  grind

end Talmud.LevirateSequence
