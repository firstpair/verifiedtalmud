import VerifiedTalmud.Catalog

namespace Talmud.PickingRevision
open Catalog
set_option autoImplicit false

def original (p : Person) (own large : Prop) :=
  p = «rabbi-yonah» ∧ (own → large)

def revised (own reciprocal : Prop) := ¬own ∧ ¬reciprocal

theorem tightening (o l r : Prop) (h : revised o r) :
    original «rabbi-yonah» o l := ⟨rfl, fun ho => (h.1 ho).elim⟩

theorem removed (o l r : Prop) :
    (original «rabbi-yonah» o l ∧ ¬revised o r) ↔
    (o ∧ l) ∨ (¬o ∧ r) := by
  unfold original revised
  grind

theorem size_insufficient :
    ¬∃ f : Prop → Prop, ∀ o l r, original «rabbi-yonah» o l →
      (revised o r ↔ f l) := by
  rintro ⟨f,h⟩
  have a := h True True False ⟨rfl,id⟩
  have b := h False True False ⟨rfl,fun _ => trivial⟩
  simp [revised] at a b
  contradiction

end Talmud.PickingRevision
