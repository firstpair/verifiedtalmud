import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 80a:6-8. Rabbi Eliezer distinguishes a domesticated mother from a wild mother when paternal status is in doubt.
MODEL: Under his refusal to count partial descent, test the possible and certain classifications across the two ancestry hypotheses. No factual claim about inheritance.
-/
namespace Talmud.PartialLineage
open Catalog

def test (v : Person) (mother father countFather : Prop) := v=«rabbi-eliezer-b-hyrcanus» ∧ mother ∧ (countFather → father)

theorem possible (m f : Prop) :
    (∃ c, test «rabbi-eliezer-b-hyrcanus» m f c) ↔ m := by
  constructor
  · rintro ⟨c,h⟩; exact h.2.1
  · intro h; exact ⟨False,rfl,h,False.elim⟩

theorem certain (m f : Prop) :
    (∀ c, test «rabbi-eliezer-b-hyrcanus» m f c) ↔ m ∧ f := by
  constructor
  · intro h; simpa [test] using h True
  · rintro ⟨a,b⟩ c; exact ⟨rfl,a,fun _ => b⟩

end Talmud.PartialLineage
