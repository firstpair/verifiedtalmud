import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 6a:10. Rabba bar bar Ḥana leaves two hairs unresolved between one and three.
MODEL: Test even the stronger hypothesis of a monotone positive integer cutoff for obstruction.
-/
namespace Talmud.UnresolvedKnot
open Catalog

def agrees (v : Person) (cut : Nat) :=
  v=«rabbah-bar-bar-chanah» ∧ 1≤cut ∧ ¬3≤cut

theorem options (k : Nat) :
    agrees «rabbah-bar-bar-chanah» k ↔ k=1 ∨ k=2 := by
  simp [agrees]; omega

theorem underdetermined (n : Nat) :
    (∃ a b, agrees «rabbah-bar-bar-chanah» a ∧ agrees «rabbah-bar-bar-chanah» b ∧ n≤a ∧ ¬n≤b) ↔ n=2 := by
  constructor
  · rintro ⟨a,b,h,k,x,y⟩; simp [agrees] at *; omega
  · intro e; exact ⟨2,1,by simp [agrees,e]⟩

end Talmud.UnresolvedKnot
