import VerifiedTalmud.Catalog

namespace Talmud.SummonedAbsentee
open Catalog
set_option autoImplicit false

def hearing (p : Person) (o s n a e : Prop) := p=«mar-ukva» ∧ ((e ↔ o ∧ s ∧ n ∧ a))

theorem objection (o s n a e : Prop) (x : hearing «mar-ukva» o s n a e) (h : o ∧ s ∧ n) : (e ↔ a) ∧ (¬e → ¬a) := by
  unfold hearing at *
  grind

theorem license (o s n a e : Prop) (x : hearing «mar-ukva» o s n a e) : (hearing «mar-ukva» o s n (¬a) e ↔ ¬o ∨ ¬s ∨ ¬n) := by
  unfold hearing at *
  grind

end Talmud.SummonedAbsentee
