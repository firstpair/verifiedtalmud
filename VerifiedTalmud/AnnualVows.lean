import VerifiedTalmud.Catalog

namespace Talmud.AnnualVows
open Catalog
set_option autoImplicit false

/-! Nedarim 23b. Distinguish two ways to instantiate the text's
memory condition. The applicability domains of the two readings
are different. Absence of coverage does not mean a binding vow. -/
inductive Recall where | forgotten | uncertainScope | known
  deriving DecidableEq

structure Occasion where
  memory : Recall
  invokes : Bool

def covered (p : Person) (x : Occasion) :=
  (p = «abaye» ∧ x.memory = .forgotten) ∨
  (p = «rava» ∧ x.memory = .uncertainScope ∧ x.invokes = true)

theorem incompatible_grounds (x : Occasion) :
    ¬ (covered «abaye» x ∧ covered «rava» x) := by
  simp [covered,«abaye»,«rava»]
  grind

theorem memory_alone_insufficient :
    ¬ ∃ test : Recall → Prop, ∀ x, test x.memory ↔ covered «rava» x := by
  rintro ⟨test,h⟩
  have a := h ⟨.uncertainScope,true⟩
  have b := h ⟨.uncertainScope,false⟩
  simp [covered,«rava»,«abaye»] at a b
  exact b a

theorem all_vows (p : Person) (year : Nat → Occasion) (n : Nat)
    (one : 0 < n) :
    (∀ i < n, covered p (year i)) ↔
      (p = «abaye» ∧ ∀ i < n, (year i).memory = .forgotten) ∨
      (p = «rava» ∧ ∀ i < n, (year i).memory = .uncertainScope ∧
        (year i).invokes = true) := by
  constructor
  · intro h
    rcases h 0 one with ⟨r,_⟩ | ⟨r,_⟩
    · subst p
      left
      simpa [covered,«abaye»,«rava»] using h
    · subst p
      right
      simpa [covered,«abaye»,«rava»] using h
  · rintro (⟨r,h⟩ | ⟨r,h⟩) i hi
    · exact Or.inl ⟨r,h i hi⟩
    · exact Or.inr ⟨r,h i hi⟩

theorem separate_readings_cannot_be_pooled :
    ∃ year : Nat → Occasion,
      (∀ i, covered «abaye» (year i) ∨ covered «rava» (year i)) ∧
      ¬ ∃ p, ∀ i, covered p (year i) := by
  refine ⟨fun i => if i = 0 then ⟨.forgotten,false⟩ else ⟨.uncertainScope,true⟩,?_,?_⟩
  · intro i
    by_cases u : i = 0 <;> simp [covered,u]
  · rintro ⟨p,h⟩
    have a := h 0
    have b := h 1
    simp [covered,«abaye»,«rava»] at a b
    exact (by decide : «abaye» ≠ «rava») (a.symm.trans b)

/-- The risk behind Rava's objection to the public lecture.
An extra premise specifies how the listeners generalize a teaching. -/
theorem overreach (x : Occasion) (h : x.memory = .uncertainScope) :
    (¬ covered «rava» x ∧ ¬ covered «abaye» x) ↔ x.invokes = false := by
  simp [covered,h,«rava»,«abaye»]

end Talmud.AnnualVows
