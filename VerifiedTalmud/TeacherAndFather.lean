import VerifiedTalmud.Catalog
/-! 85a:9–11. Keep the roles apart in the story of Yose son of Elazar. The narrator links the fruit to the son and the winning of souls to his mentor. No catalog identity is postulated for the son. -/
namespace Talmud.TeacherAndFather
open Catalog

def roles (father mentor sponsor : Person) := father = «rabbi-elazar-b-shimon» ∧ mentor = «rabbi-shimon-b-r-yose-b-laqonya» ∧ sponsor = «rabi»
theorem separate (f m s : Person) (h : roles f m s) : [f,m,s].Nodup := by
  rcases h with ⟨rfl,rfl,rfl⟩; decide
theorem identify (f m s p : Person) (h : roles f m s) (inStory : p ∈ [f,m,s])
    (nf : p ≠ f) (ns : p ≠ s) : p = «rabbi-shimon-b-r-yose-b-laqonya» := by
  simp at inStory
  exact (inStory.resolve_left nf).resolve_right ns |>.trans h.2.1

end Talmud.TeacherAndFather
