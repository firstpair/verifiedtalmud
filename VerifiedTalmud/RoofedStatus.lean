import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 9:5:2. Rav Huna denies public status to the roofed space. The discussion distinguishes a prohibition from liability.
MODEL: Test only the implication from a prohibition to public status. Public status is a necessary condition for the liability considered.
-/
namespace Talmud.RoofedStatus
open Catalog

def possible (v : Person) (roof isPublic liable : Prop) :=
  (v=«rav-huna» → roof → ¬isPublic) ∧ (liable → isPublic)

theorem consequence (r p l : Prop) (h : possible «rav-huna» r p l) :
    l → ¬r := by
  intro x y; exact h.1 rfl y (h.2 x)

theorem counterexample :
    ∃ ban p l : Prop, possible «rav-huna» True p l ∧ ban ∧ ¬p ∧ ¬l := by
  exact ⟨True,False,False,by simp [possible]⟩

end Talmud.RoofedStatus
