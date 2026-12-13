import VerifiedTalmud.Catalog
/-! 28a:3–5. DISPUTE Unirrigated grain field only. Keep the twelve months in the middle fixed and require possession at both ends. -/
namespace Talmud.OuterMonths
open Catalog

def holds (p : Person) (first last : Nat) :=
  (p = «rabbi-yishmael-b-elisha» ∧ 3 ≤ first ∧ 3 ≤ last) ∨ (p = «rabbi-akiva» ∧ 1 ≤ first ∧ 1 ≤ last)

theorem nested (x y : Nat) (h : holds «rabbi-yishmael-b-elisha» x y) : holds «rabbi-akiva» x y := by
  have d : «rabbi-yishmael-b-elisha» ≠ «rabbi-akiva» := by decide
  simp [holds,d,Ne.symm d] at *
  omega

theorem minima (n : Nat) :
    ((∃ x y, holds «rabbi-yishmael-b-elisha» x y ∧ n = x+12+y) ↔ 18 ≤ n) ∧
    ((∃ x y, holds «rabbi-akiva» x y ∧ n = x+12+y) ↔ 14 ≤ n) := by
  have d : «rabbi-yishmael-b-elisha» ≠ «rabbi-akiva» := by decide
  simp only [holds,d,Ne.symm d,true_and,false_and,or_false,false_or]
  constructor
  · constructor
    · rintro ⟨x,y,h,e⟩; omega
    · intro h; exact ⟨3,n-15,by omega⟩
  · constructor
    · rintro ⟨x,y,h,e⟩; omega
    · intro h; exact ⟨1,n-13,by omega⟩

theorem split : holds «rabbi-yishmael-b-elisha» 3 3 ∧ ¬ holds «rabbi-yishmael-b-elisha» 1 5 ∧ holds «rabbi-akiva» 1 5 := by
  unfold holds
  decide

end Talmud.OuterMonths
