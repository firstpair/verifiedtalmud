import VerifiedTalmud.Catalog

namespace Talmud.ComparableHeir
open Catalog
set_option autoImplicit false

/- The objection gives both figures descendants despite different verbs. -/
def correctedRecord (teacher a b : Person) (son sleep : Person → Prop) :=
  teacher = «rabbi-pinehas-b-hama» ∧ a = «king-david» ∧ b = «yoav» ∧
  son a ∧ son b ∧ sleep a ∧ ¬sleep b

theorem existence_fails (s t : Person → Prop)
    (h : correctedRecord «rabbi-pinehas-b-hama» «king-david» «yoav» s t) :
    ¬∃ f : Prop → Prop, ∀ p, t p ↔ f (s p) := by
  rintro ⟨f,hf⟩
  obtain ⟨_,_,_,sd,sj,td,tj⟩ := h
  have a := hf «king-david»
  have b := hf «yoav»
  rw [propext (iff_true_intro sd)] at a
  rw [propext (iff_true_intro sj)] at b
  exact tj (b.mpr (a.mp td))

theorem required_contrast (s t peer : Person → Prop)
    (h : correctedRecord «rabbi-pinehas-b-hama» «king-david» «yoav» s t)
    (rule : ∀ p, t p ↔ s p ∧ peer p) :
    peer «king-david» ∧ ¬peer «yoav» := by
  unfold correctedRecord at h
  grind

end Talmud.ComparableHeir
