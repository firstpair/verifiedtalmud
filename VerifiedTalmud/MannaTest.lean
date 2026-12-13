import VerifiedTalmud.Catalog

namespace Talmud.MannaTest
open Catalog
set_option autoImplicit false

def record (reporter judge : Person) (first second claim : Prop) :=
  reporter = «rabbi-yose-b-chalafta» ∧ judge = «moses» ∧ (first → claim) ∧ (second → ¬claim)

theorem coherent (f s : Prop) :
    (∃ c : Prop, record «rabbi-yose-b-chalafta» «moses» f s c) ↔ ¬(f ∧ s) := by
  constructor
  · rintro ⟨c,_,_,a,b⟩ ⟨h,k⟩
    exact b k (a h)
  · intro h
    exact ⟨f,rfl,rfl,id,fun hs hf => h ⟨hf,hs⟩⟩

theorem unique_verdict (f s : Prop) :
    (∀ a b, record «rabbi-yose-b-chalafta» «moses» f s a → record «rabbi-yose-b-chalafta» «moses» f s b → (a ↔ b)) ↔ f ∨ s := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro g
    have k := h True False ⟨rfl,rfl,fun _ => trivial,fun hs => (g (.inr hs)).elim⟩
      ⟨rfl,rfl,fun hf => g (.inl hf),fun _ => id⟩
    exact k.mp trivial
  · unfold record
    grind

end Talmud.MannaTest
