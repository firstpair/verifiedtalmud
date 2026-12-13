import VerifiedTalmud.Catalog
/-! 49b:3. INTERPRETATION The cited exemplars are not required. Contrast strength recognized by peers and wealth recognized by townspeople. -/
namespace Talmud.LocalStanding
open Catalog

inductive Trait where | strength | wealth deriving DecidableEq
abbrev exemplar (p : Person) (t : Trait) :=
  (t = .strength ∧ (p = «abner» ∨ p = «yoav»)) ∨
  (t = .wealth ∧ (p = «rabbi-elazar-b-charsum» ∨ p = «rabbi-elazar-b-azaryah»))

theorem distinguish (p : Person) (x y : Trait) (h : exemplar p x) (k : exemplar p y) :
    x = y := by
  rcases h with ⟨rfl,rfl|rfl⟩ | ⟨rfl,rfl|rfl⟩ <;> cases y <;> revert k <;> decide

theorem pair (t : Trait) : (exemplar «abner» t ↔ exemplar «yoav» t) ∧
    (exemplar «rabbi-elazar-b-charsum» t ↔ exemplar «rabbi-elazar-b-azaryah» t) ∧ (exemplar «abner» t ↔ ¬exemplar «rabbi-elazar-b-charsum» t) := by
  cases t <;> decide

end Talmud.LocalStanding
