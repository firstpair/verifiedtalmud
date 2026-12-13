import VerifiedTalmud.Catalog
/-! 37b:6–12. ARGUMENT A proposed analogy between the nazirite and the purification offering. The two sides share the obstacle to derivation from sacrificial law. -/
namespace Talmud.TeachingDirections
open Catalog

inductive TextCase where | nazir | offering deriving DecidableEq
abbrev derives (p : Option Person) (source target : TextCase) :=
  source = target ∨ (p = some «rabbi-akiva» ∧ source = .nazir ∧ target = .offering)

theorem contested (x y : TextCase) :
    (derives (some «rabbi-akiva») x y ∧ ¬derives none x y) ↔ x = .nazir ∧ y = .offering := by
  cases x <;> cases y <;> decide

theorem enough (p : Option Person) (x : TextCase) :
    (∀ y, derives p x y) ↔ p = some «rabbi-akiva» ∧ x = .nazir := by
  constructor
  · intro h
    have a := h .nazir
    have b := h .offering
    cases x <;> simp [derives] at *
    exact b
  · rintro ⟨rfl,rfl⟩ y; cases y <;> decide

end Talmud.TeachingDirections
