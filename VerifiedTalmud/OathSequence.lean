import VerifiedTalmud.Catalog

namespace Talmud.OathSequence
open Catalog
set_option autoImplicit false

def reports (r a b : Person) (firstA firstB strictA strictB : Prop) :=
  r = «rebbi-crispus» ∧ a = «rabbi-yochanan-b-napacha» ∧ b = «rabbi-shimon-b-lakish» ∧
  (firstA ↔ ¬firstB) ∧ (firstA ↔ strictA) ∧ (firstB ↔ strictB)

theorem opposed (a b s t : Prop)
    (h : reports «rebbi-crispus» «rabbi-yochanan-b-napacha» «rabbi-shimon-b-lakish» a b s t) :
    s ↔ ¬t := by
  unfold reports at h
  grind

theorem unresolved (a : Prop) :
    ∃ b s t, reports «rebbi-crispus» «rabbi-yochanan-b-napacha» «rabbi-shimon-b-lakish» a b s t := by
  exact ⟨¬a,a,¬a,rfl,rfl,rfl,by simp,Iff.rfl,Iff.rfl⟩

end Talmud.OathSequence
