import VerifiedTalmud.Catalog
import VerifiedTalmud.TwoInheritances

/-!
SOURCE: Bava Batra 111b:14. Yishmael's consecutive narratives in 111b:14–15 and the alternative route discussed on 112a.
MODEL: Distinguish a common explanation from independently chosen routes.
-/
namespace Talmud.SeparateRoutes
open Catalog

open TwoInheritances TwoInheritances.Route

theorem independent (r : Route) :
    (∃ s, explains «pinchas» r ∧ explains «seguv» s) ∧
      ((explains «pinchas» r ∧ explains «seguv» r) ↔ r = wife) := by
  refine ⟨⟨wife,?_,((joint wife).mpr rfl).2⟩,joint r⟩
  cases r <;> simp [explains]

theorem forcing (rule : Route → Route → Prop) :
    (∀ a b, explains «pinchas» a → explains «seguv» b → rule a b → a = wife) ↔
       ¬ rule mother wife := by
  constructor
  · intro h q
    have k := h mother wife ambiguity.2 ((joint wife).mpr rfl).2 q
    contradiction
  · intro h a b _ eb r
    have k := (joint b).mp ⟨by cases b <;> simp [explains],eb⟩
    cases a
    · rfl
    · rw [k] at r; exact False.elim (h r)

end Talmud.SeparateRoutes
