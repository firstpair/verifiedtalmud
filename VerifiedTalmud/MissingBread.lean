import VerifiedTalmud.Catalog

namespace Talmud.MissingBread
open Catalog
set_option autoImplicit false

/- Reconstruct the explanation of the omitted bread as a sufficient reason.
   The service constraint, not the omission alone, is a modeling premise. -/
def account (reporter source host preparer : Person) (strict affected : Prop) :=
  reporter = «efrayim-mikshaa-a-student-of-rabbi-meir» ∧ source = «rabbi-meir» ∧
  host = «abraham» ∧ preparer = «sarah» ∧ strict ∧ affected

theorem omission (s a served : Prop)
    (h : account «efrayim-mikshaa-a-student-of-rabbi-meir» «rabbi-meir» «abraham» «sarah» s a)
    (rule : served → s → ¬a) : ¬served :=
  fun bread => rule bread h.2.2.2.2.1 h.2.2.2.2.2

theorem minimal (s a : Prop) :
    (∀ served : Prop, (served → s → ¬a) → ¬served) ↔
    account «efrayim-mikshaa-a-student-of-rabbi-meir» «rabbi-meir» «abraham» «sarah» s a := by
  unfold account
  constructor
  · intro h
    have contra := h True
    grind
  · grind

theorem not_converse :
    ∃ s a served : Prop, (served → s → ¬a) ∧ ¬served ∧
    ¬account «efrayim-mikshaa-a-student-of-rabbi-meir» «rabbi-meir» «abraham» «sarah» s a :=
  ⟨True,False,False,by simp [account]⟩

end Talmud.MissingBread
