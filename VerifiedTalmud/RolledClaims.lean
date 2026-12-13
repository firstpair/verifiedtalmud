import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shevuot 7:8:2. Zeira requires payment of all claims or an oath covering the claims rolled onto the first. The initial dispute is over two denars.
MODEL: finite or infinite families of claims already admitted to the procedure. Distinguish one global choice from separate choices per claim.
-/
namespace Talmud.RolledClaims
open Catalog

def resolved {α : Type} (v : Person) (paid sworn : α → Prop) :=
  v = «rav-zera» ∧ ((∀ i, paid i) ∨ (∀ i, sworn i))

theorem failure {α : Type} (p s : α → Prop) :
    ¬resolved «rav-zera» p s ↔ ∃ i j, ¬p i ∧ ¬s j := by
  simp [resolved]

theorem mixedPayment :
    ∃ paid sworn : Bool → Prop, (∀ x, paid x ∨ sworn x) ∧
      ¬resolved «rav-zera» paid sworn := by
  refine ⟨(· = true),(· = false),?_,?_⟩
  · intro b
    cases b <;> simp
  · rw [failure]
    exact ⟨false,true,by decide⟩

theorem singleton {α : Type} (p s : α → Prop) (i : α) (one : ∀ j, j = i) :
    resolved «rav-zera» p s ↔ p i ∨ s i := by
  simp [resolved]
  constructor
  · exact fun h => h.imp (· i) (· i)
  · rintro (h|h)
    · exact Or.inl fun j => (one j).symm ▸ h
    · exact Or.inr fun j => (one j).symm ▸ h

end Talmud.RolledClaims
