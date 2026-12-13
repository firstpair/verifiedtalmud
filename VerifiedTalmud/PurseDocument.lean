import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 70b:1-5. Both courts can accept Rav Ḥisda’s defense yet disagree on recovery after a father’s silence.
MODEL: Assume equal loan and deposit halves with claimant oath. Model the two treatments of silence as competing alternatives.
-/
namespace Talmud.PurseDocument
open Catalog

def test (v : Person) (half recovery : Nat) := v=«rav-chisda» ∧ (recovery=half ∨ recovery=2*half)

theorem range (h x y : Nat) (a : test «rav-chisda» h x) (b : test «rav-chisda» h y) (k : x<y) :
    y=2*x ∧ y-x=h := by
  simp [test] at * <;> omega

theorem inverse (x : Nat) :
    (∃ a b, a<b ∧ test «rav-chisda» a x ∧ test «rav-chisda» b x) ↔ 0<x ∧ x%2=0 := by
  constructor
  · rintro ⟨a,b,p,h,k⟩; simp [test] at *; omega
  · intro p; exact ⟨x/2,x,by simp [test]; omega⟩

end Talmud.PurseDocument
