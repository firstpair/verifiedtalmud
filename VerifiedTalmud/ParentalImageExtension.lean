import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Horayot 2:5:5. Huna in Mattanah’s name mentions the image of Joseph’s father. Abin adds Rachel’s image too.
MODEL: Model the images by an arbitrary predicate on people. Interpret the addition cumulatively while leaving further images open.
-/
namespace Talmud.ParentalImageExtension
open Catalog

def test (v : Person) (seen : Person → Prop) := seen v

theorem criterion (seen : Person → Prop) (_h : test «jacob» seen) (_k : test «rachel» seen) :
    ¬(∀ p q, seen p → seen q → p=q) := by
  intro unique
  have x := unique «jacob» «rachel» _h _k
  simp [«jacob»,«rachel»] at x

theorem boundary :
    (∃ seen : Person → Prop, test «jacob» seen ∧ test «rachel» seen) ∧ (∃ seen : Person → Prop, test «jacob» seen ∧ ¬test «rachel» seen) := by
  exact ⟨⟨fun _ => True,trivial,trivial⟩,⟨fun p => p=«jacob»,rfl,by simp [test,«jacob»,«rachel»]⟩⟩

end Talmud.ParentalImageExtension
