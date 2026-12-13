import VerifiedTalmud.Catalog

namespace Talmud.IncidentalCooking
open Catalog
set_option autoImplicit false

/-! DISPUTE 38a:6–8. MODELING isolate the rejected cooking argument
and the eventual uncertainty about species. Hold other issues fixed. -/
def bar (foreign intended doubtful : Prop) := doubtful ∨ (foreign ∧ intended)
def caseOf (p : Person) (foreign intended doubtful : Prop) :=
  (p = «rav-berona» ∧ foreign ∧ ¬intended ∧ doubtful) ∨
  (p = «rabbi-yochanan-b-napacha» ∧ foreign ∧ ¬intended ∧ ¬doubtful)

theorem actor_matters (i d : Prop) :
    (bar True i d ∧ ¬bar False i d) ↔ i ∧ ¬d := by
  unfold bar
  grind

theorem meadow (f i d : Prop) (h : caseOf «rav-berona» f i d) :
    bar f i d ∧ bar (¬f) i d ∧ ¬bar f i False := by
  have : «rav-berona» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold caseOf at h
  unfold bar
  grind

theorem no_actor_test :
    ¬∃ rule : Prop → Prop, ∀ p f i d, caseOf p f i d → (rule f ↔ bar f i d) := by
  rintro ⟨rule,h⟩
  have a := h «rav-berona» True False True (Or.inl ⟨rfl,trivial,id,trivial⟩)
  have b := h «rabbi-yochanan-b-napacha» True False False (Or.inr ⟨rfl,trivial,id,id⟩)
  simp [bar] at a b
  exact b a

end Talmud.IncidentalCooking
