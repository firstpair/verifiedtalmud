import VerifiedTalmud.Catalog

namespace Talmud.PressingPlans
open Catalog
set_option autoImplicit false

/-! SOURCE compare like-for-like grapes or olives eventually pressed.
MODEL two independent flags for initial validity and repetition. -/
def reported (p : Person) (intended valid repeatDue : Prop) :=
  p = «rebbi-hillel» ∧ valid ∧ (repeatDue ↔ intended)

theorem infer_plan (a b v w r : Prop)
    (h : reported «rebbi-hillel» a v r) (k : reported «rebbi-hillel» b w r) :
    a ↔ b := h.2.2.symm.trans k.2.2

theorem same_validity (r : Prop) :
    ∃ a b, reported «rebbi-hillel» a True r ∧
      reported «rebbi-hillel» b True (¬r) ∧ ¬(a ↔ b) := by
  exact ⟨r,¬r,⟨rfl,trivial,Iff.rfl⟩,⟨rfl,trivial,Iff.rfl⟩,by grind⟩

theorem no_validity_only :
    ¬∃ rule : Prop → Prop, ∀ a, reported «rebbi-hillel» a True (rule True) := by
  rintro ⟨rule,h⟩
  exact (infer_plan _ _ _ _ _ (h True) (h False)).mp trivial

end Talmud.PressingPlans
