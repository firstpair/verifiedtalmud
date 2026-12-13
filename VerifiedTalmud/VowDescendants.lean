import VerifiedTalmud.Catalog

namespace Talmud.VowDescendants
open Catalog
set_option autoImplicit false

/-! SOURCE three representative branches in the discussion of
the vow. This classifies examples, not all historical descendants. -/
def branches (p : Person) := p = «ishmael» ∨ p = «esau» ∨ p = «jacob»
def throughIsaac (p : Person) := p = «esau» ∨ p = «jacob»
def selects (via p : Person) := via = «rebbi-gershom» ∧ p = «jacob»

theorem two_filters (p : Person) (h : branches p) :
    selects «rebbi-gershom» p ↔ p ≠ «ishmael» ∧ p ≠ «esau» := by
  rcases h with rfl|rfl|rfl <;> simp [selects] <;> decide

theorem residual (p : Person) :
    (throughIsaac p ∧ ¬selects «rebbi-gershom» p) ↔ p = «esau» := by
  have : «esau» ≠ «jacob» := by decide
  unfold throughIsaac selects
  grind

theorem no_isaac_only :
    ¬∃ f : Prop → Prop, ∀ p, throughIsaac p → (f (throughIsaac p) ↔ selects «rebbi-gershom» p) := by
  rintro ⟨f,h⟩
  have a := h «jacob» (Or.inr rfl)
  have b := h «esau» (Or.inl rfl)
  simp [throughIsaac,selects,show «esau» ≠ «jacob» by decide] at a b
  exact b a

end Talmud.VowDescendants
