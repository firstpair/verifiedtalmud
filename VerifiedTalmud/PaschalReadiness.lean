import VerifiedTalmud.Catalog

namespace Talmud.PaschalReadiness
open Catalog
set_option autoImplicit false

def disagrees (p : Person) (v e : Prop) := p=«rav-sheshet-b-rav-idi» ∧ (¬(v ↔ e))

theorem exampleCase (v e : Prop) (h : e → v) : disagrees «rav-sheshet-b-rav-idi» v e ↔ v ∧ ¬e := by
  unfold disagrees at *
  grind

theorem change (v e f : Prop) (h : disagrees «rav-sheshet-b-rav-idi» v e) (a : e → v) (x : f) : v ∧ ¬e ∧ ¬disagrees «rav-sheshet-b-rav-idi» v f := by
  unfold disagrees at *
  grind

end Talmud.PaschalReadiness
