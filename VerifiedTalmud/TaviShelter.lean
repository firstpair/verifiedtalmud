import VerifiedTalmud.Catalog

namespace Talmud.TaviShelter
open Catalog
set_option autoImplicit false

/-! SOURCE the two inferences are separate. MODEL only the
sukkah question with no other obstacle to fulfillment. -/
def compliant (obliged : Person → Prop) (p : Person) (counts : Prop) :=
  ¬obliged p ∨ counts
def lessons (obliged : Person → Prop) (counts : Prop) :=
  ¬obliged «tavi» ∧ ¬counts

theorem separate (o : Person → Prop) (c : Prop) :
    lessons o c ↔ compliant o «tavi» c ∧ ¬c := by
  unfold lessons compliant
  grind

theorem cannot_infer_bed (o : Person → Prop) (h : ¬o «tavi») :
    compliant o «tavi» False ∧ compliant o «tavi» True :=
  ⟨Or.inl h,Or.inr trivial⟩

theorem transfer_limit (o : Person → Prop) (c : Prop) (k : lessons o c)
    (p : Person) (h : o p) :
    compliant o «tavi» c ∧ ¬compliant o p c ∧ p ≠ «tavi» := by
  unfold lessons at k
  unfold compliant
  grind

theorem two_conclusions (o : Person → Prop) (p : Person) (c : Prop) (h : o p) :
    (compliant o «tavi» c ∧ ¬compliant o p c) ↔ lessons o c := by
  unfold compliant lessons
  grind

end Talmud.TaviShelter
