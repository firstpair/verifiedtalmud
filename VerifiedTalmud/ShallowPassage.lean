import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 43a:11-16. Rava’s shallow-water answer is used against two arguments for limits above ten.
MODEL: Represent the two accounts as requiring explanation either by shallow travel or by limits applying above ten. Necessity is relative to these two explanations.
-/
namespace Talmud.ShallowPassage
open Catalog

def compatible (v : Person) (above first second : Prop) :=
  v=«rava» ∧ (above ∨ first) ∧ (above ∨ second)

theorem forced (a b : Prop) :
    (∀ h, compatible «rava» h a b → h) ↔ ¬a ∨ ¬b := by
  constructor
  · intro k; have e:=k False; simp [compatible] at e; grind
  · unfold compatible; grind

theorem secondMatters (a b : Prop) :
    (∃ h, compatible «rava» h a True ∧ ¬compatible «rava» h a b) ↔ a ∧ ¬b := by
  constructor
  · rintro ⟨h,k,l⟩; unfold compatible at *; grind
  · intro h; exact ⟨False,by simp [compatible,h.1,h.2]⟩

end Talmud.ShallowPassage
