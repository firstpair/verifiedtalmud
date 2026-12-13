import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Horayot 1:3:2. Hizqiah and Hila's partitive readings.
MODEL: study the partial-elimination requirement only. A predicate
marks the cases set aside within the chosen subject.
-/
namespace Talmud.PartialRuling
open Catalog

variable {α : Type}
def partialRule (teacher : Person) (removed : α → Prop) :=
  (teacher = «rabbi-hizkiyah» ∨ teacher = «rabbi-ila-jerusalem») ∧
    (∃ x, removed x) ∧ (∃ y, ¬removed y)

theorem localTest (p : α → Prop) (x : α) (h : p x) :
    partialRule «rabbi-hizkiyah» p ↔ ¬∀ y, p y := by
  simp [partialRule, show ∃ a, p a from ⟨x,h⟩]

theorem unionTest (p q : α → Prop) (h : partialRule «rabbi-ila-jerusalem» p) :
    partialRule «rabbi-ila-jerusalem» (fun x => p x ∨ q x) ↔
      ∃ y, ¬p y ∧ ¬q y := by
  unfold partialRule at *
  grind

theorem twoPartial :
    ∃ p q : Bool → Prop, partialRule «rabbi-hizkiyah» p ∧
      partialRule «rabbi-ila-jerusalem» q ∧
      ¬partialRule «rabbi-hizkiyah» (fun x => p x ∨ q x) := by
  refine ⟨(· = true),(· = false),?_⟩
  simp [partialRule]

end Talmud.PartialRuling
