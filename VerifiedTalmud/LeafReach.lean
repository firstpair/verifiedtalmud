import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 32a:13-14. Abaye reconciles contrary rulings about Iron Mountain palms by whether one leaf reaches the next base.
MODEL: Three consecutive leaves with bases in order. Lengths denote reach measured along the spine. Only the two local tests are modeled.
-/
namespace Talmud.LeafReach
open Catalog

def joins (v : Person) (base reach nextBase : Nat) :=
  v=«abaye» ∧ nextBase≤base+reach

theorem chain (a x b y c : Nat) (h : joins «abaye» a x b) (k : joins «abaye» b y c) :
    c≤a+x+y ∧ (c=a+x+y ↔ b=a+x ∧ c=b+y) := by
  unfold joins at *; omega

theorem converse :
    ∃ x y : Nat, 8=x+y ∧ joins «abaye» 0 x 3 ∧ ¬ joins «abaye» 3 y 8 := by
  exact ⟨4,4,by simp [joins]⟩

end Talmud.LeafReach
