import VerifiedTalmud.Catalog
/-! 1:4:1. DISPUTE Restrict to documents issued by a gentile court, excluding private instruments. Keep this comparison separate from Samaritan witnesses. -/
namespace Talmud.CourtDocuments
open Catalog

inductive Kind where | property | divorce | freedom deriving DecidableEq
abbrev accepts (p : Option Person) (k : Kind) := p = some «shimon-bar-yochai» ∨ k = .property

theorem exceptionPair (k : Kind) :
    (accepts (some «shimon-bar-yochai») k ∧ ¬ accepts none k) ↔ k = .divorce ∨ k = .freedom := by
  cases k <;> decide

theorem detect (p : Option Person) (h : p = some «shimon-bar-yochai» ∨ p = none) (k : Kind)
    (hk : k ≠ .property) : accepts p k ↔ ∀ j, accepts p j := by
  constructor
  · intro ok j
    rcases h with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inl (ok.resolve_right hk)
  · intro all
    exact all k

end Talmud.CourtDocuments
