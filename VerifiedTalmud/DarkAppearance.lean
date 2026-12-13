import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 47b:3. Rava distinguishes a kohl-like appearance from ink black.
MODEL: Restrict to the two descriptions in this line. Consider information loss if both are recorded simply as dark, without generalizing to other colors.
-/
namespace Talmud.DarkAppearance
open Catalog

def fits (v : Person) (ink : Bool) := v=«rava» ∧ ink=false

theorem encoding (label : Bool → Nat) :
    (∃ f : Nat → Prop, ∀ i, fits «rava» i ↔ f (label i)) ↔ label false ≠ label true := by
  constructor
  · rintro ⟨f,h⟩ e; have a:=h false; have b:=h true; rw [e] at a; simp [fits] at a b; grind
  · intro h; exact ⟨fun x => label false=x,fun i => by cases i <;> simp [fits,h]⟩

theorem ambiguous (i j : Bool) :
    (fits «rava» i ↔ fits «rava» j) ↔ i=j := by
  cases i <;> cases j <;> simp [fits]

end Talmud.DarkAppearance
