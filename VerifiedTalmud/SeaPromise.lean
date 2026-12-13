import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 118b:2-5. The account following Natan’s attribution compares Pharaoh’s six hundred with Sisera’s nine hundred to interpret the promised one and a half.
MODEL: Only the numbers in the cited verses are compared. No assumption that the counts measure populations or historical totals.
-/
namespace Talmud.SeaPromise
open Catalog

def reported (v : Person) (n : Nat) :=
  (v=«pharaoh» ∧ n=600) ∨ (v=«sisera» ∧ n=900)

theorem ratio (p s : Nat) (h : reported «pharaoh» p) (k : reported «sisera» s) :
    2*s=3*p ∧ s-p=p/2 := by
  simp [reported,«pharaoh»,«sisera»] at *; omega

theorem stability (p s a b : Nat) (h : reported «pharaoh» p) (k : reported «sisera» s) :
    2*(s+b)=3*(p+a) ↔ ∃ n, a=2*n ∧ b=3*n := by
  have r:=ratio p s h k; constructor
  · intro e; exact ⟨a/2,by omega,by omega⟩
  · rintro ⟨n,x,y⟩; omega

end Talmud.SeaPromise
