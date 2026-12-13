import VerifiedTalmud.Catalog

namespace Talmud.CovenantCredit
open Catalog
set_option autoImplicit false

def credit (p : Person) (v g c : Prop) := p=«rabbi-yose-b-chanina» ∧ ((c ↔ v ∨ g))

theorem ambiguity (g : Prop) : (credit «rabbi-yose-b-chanina» True g True ∧ credit «rabbi-yose-b-chanina» False g True) ↔ g := by
  unfold credit at *
  grind

theorem diagnostic (v g c : Prop) (x : credit «rabbi-yose-b-chanina» v g c) (n : ¬g) : (c ↔ v) ∧ ¬credit «rabbi-yose-b-chanina» (¬v) g c := by
  unfold credit at *
  grind

end Talmud.CovenantCredit
