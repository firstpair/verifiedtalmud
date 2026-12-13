import VerifiedTalmud.Catalog
/-! 9:4:1. EXCEPTION Keep the general list fixed, distinguishing the presumption of hemp from an independently exempt shoe. -/
namespace Talmud.HempInspection
open Catalog

inductive Origin where | local | coast | overseas deriving DecidableEq
abbrev inspect (p : Option Person) (o : Origin) (exemptShoe : Bool) :=
  exemptShoe = false ∧ (p ≠ some «rabbi-yose-b-chalafta» ∨ o = .local)

theorem difference (o : Origin) (s : Bool) :
    (inspect none o s ∧ ¬inspect (some «rabbi-yose-b-chalafta») o s) ↔
    s = false ∧ (o = .coast ∨ o = .overseas) := by
  cases o <;> cases s <;> decide

theorem independent (s : Bool) :
    (∀ o, ¬inspect (some «rabbi-yose-b-chalafta») o s) ↔ s = true := by
  constructor
  · intro h
    have := h .local
    cases s <;> revert this <;> decide
  · rintro rfl o; simp [inspect]

end Talmud.HempInspection
