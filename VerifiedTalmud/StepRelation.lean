import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 2:4:8. Haggai tests Rav's corresponding-male rule in 2:4:6 against the stepson case.
MODEL: Predicates range over relation pairs, not actual persons. No repair of the rule is attributed to Rav.
-/
namespace Talmud.StepRelation
open Catalog

def rule (v : Person) (included female wife : Nat → Prop) :=
  v = «rav» ∧ ∀ i, included i → female i → wife i

def objection (v : Person) (female wife : Nat → Prop) (i : Nat) :=
  v = «rabbi-haggai» ∧ female i ∧ ¬ wife i

theorem exclusion (d f w : Nat → Prop) (i : Nat)
    (h : rule «rav» d f w) (x : objection «rabbi-haggai» f w i) : ¬ d i := by
  intro hi
  exact x.2.2 (h.2 i hi x.2.1)

theorem maximal (d f w : Nat → Prop) :
    rule «rav» d f w ↔ ∀ i, objection «rabbi-haggai» f w i → ¬ d i := by
  constructor
  · intro h i; exact exclusion d f w i h
  · intro h
    refine ⟨rfl, ?_⟩
    intro i hd hf
    apply Classical.byContradiction
    intro hw
    exact h i ⟨rfl,hf,hw⟩ hd

end Talmud.StepRelation
