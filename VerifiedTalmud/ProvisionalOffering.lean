import VerifiedTalmud.Catalog
/-! 25b:6. DISTINCTION Rav Yosef explains “complete” by separating the five definite offerings from the provisional one. -/
namespace Talmud.ProvisionalOffering
open Catalog

inductive Kind where | definite (index : Fin 5) | provisional deriving DecidableEq
def complete (p : Person) (k : Kind) := p = «rav-yosef-b-chiyya» ∧ ∃ i, k = .definite i

theorem unfinished (k : Kind) : ¬complete «rav-yosef-b-chiyya» k ↔ k = .provisional := by
  cases k <;> simp [complete]

theorem unique (k : Kind) (h : complete «rav-yosef-b-chiyya» k) : ∃ i, ∀ j, k = .definite j ↔ j = i := by
  obtain ⟨_,i,rfl⟩ := h
  exact ⟨i,fun j => by simp [eq_comm]⟩

end Talmud.ProvisionalOffering
