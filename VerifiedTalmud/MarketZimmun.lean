import VerifiedTalmud.Catalog

namespace Talmud.MarketZimmun
open Catalog
set_option autoImplicit false

/-! Exactly one diner has left a group that ate together.
The group of ten concerns invoking the Name. -/
inductive Group where | three | ten
inductive Argument where | proper | appearance
def speaker : Argument → Person
  | .proper => «mar-zutra»
  | .appearance => «rav-ashi»

def remote (a : Argument) (g : Group) :=
  match a with
  | .proper => g = Group.three
  | .appearance => g = Group.ten

def counts (a : Argument) (g : Group) (back called responds : Prop) :=
  back ∨ (remote a g ∧ called ∧ responds)

theorem dispute (g : Group) (b c r : Prop) :
    ¬(counts .proper g b c r ↔ counts .appearance g b c r) ↔ ¬b ∧ c ∧ r := by
  cases g <;> simp [counts,remote] <;> grind

theorem name_condition (a : Argument) :
    (∀ b c r, counts a .ten b c r → b) ↔ speaker a = «mar-zutra» := by
  cases a
  · exact iff_of_true (by simp [counts,remote]) rfl
  · exact iff_of_false (fun k => k False True True (.inr ⟨rfl,trivial,trivial⟩)) (by decide)

theorem reversed (a : Argument) :
    (∀ b c r, counts a .three b c r → b) ↔ speaker a = «rav-ashi» := by
  cases a
  · exact iff_of_false (fun k => k False True True (.inr ⟨rfl,trivial,trivial⟩)) (by decide)
  · exact iff_of_true (by simp [counts,remote]) rfl

def original : Group → Option Person
  | .three => some «rav-dimi-b-yosef»
  | .ten => none

theorem abaye (g : Group) (h : original g = some «rav-dimi-b-yosef») (c r : Prop) :
    counts .proper g False c r ↔ c ∧ r := by
  cases g <;> simp [original,counts,remote] at *

theorem identification (a : Argument) (b c r : Prop) :
    (counts a .three b c r ∧ ¬counts a .ten b c r) ↔
    speaker a = «mar-zutra» ∧ ¬b ∧ c ∧ r := by
  have h : «rav-ashi» ≠ «mar-zutra» := by decide
  cases a <;> simp [counts,remote,speaker,h] <;> grind

end Talmud.MarketZimmun
