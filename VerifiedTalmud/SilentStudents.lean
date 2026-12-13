import VerifiedTalmud.Catalog
/-! 3a:3–7. The description concerns two particular students. Preserve both kinship reports and keep the ability to learn distinct from speaking and from the separate reading about teaching. -/
namespace Talmud.SilentStudents
open Catalog

structure Student where
  speaks : Prop
  learned : Prop
def narrative (p elder : Person) (_grandchildren : Bool) (x y : Student) :=
  p = «rabi» ∧ elder = «rabbi-yohanan-b-gudgada» ∧
  ¬x.speaks ∧ ¬y.speaks ∧ x.learned ∧ y.learned
theorem refutation (b : Bool) (x y : Student) (h : narrative «rabi» «rabbi-yohanan-b-gudgada» b x y) :
    ¬(∀ s ∈ [x,y], s.learned → s.speaks) := by
  obtain ⟨_,_,u,_,v,_⟩ := h
  exact fun f => u (f x (by simp) v)
theorem both (b : Bool) (x y : Student) (h : narrative «rabi» «rabbi-yohanan-b-gudgada» b x y) (s : Student)
    (hs : s ∈ [x,y]) : s.learned ∧ ¬s.speaks := by
  simp at hs; rcases hs with rfl|rfl <;> unfold narrative at h <;> grind
theorem noConverse : ∃ s : Student, ¬s.speaks ∧ ¬s.learned := ⟨⟨False,False⟩,id,id⟩

end Talmud.SilentStudents
