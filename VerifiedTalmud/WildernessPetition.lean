import VerifiedTalmud.Catalog

namespace Talmud.WildernessPetition
open Catalog

/- SOURCE: Bava Kamma 92a:21–23.
MODELING: Order Moses’ petitions by text. Encode the three intermediate obstacles by the number of clauses already uttered. The final request itself does not establish its outcome. -/

def stage (p : Person) (n : Nat) (admitted discusses : Prop) := p=«moses» ∧ 1≤n ∧ n≤3 ∧ (admitted ↔ 2≤n) ∧ (discusses ↔ 3≤n)

theorem middle (n : Nat) (a d : Prop) (h : stage «moses» n a d) : a ∧ ¬d ↔ n=2 := by
  unfold stage at *
  grind

theorem distance (a b : Nat) (x y : Prop) (h : stage «moses» a False x) (k : stage «moses» b y True) : b=a+2 := by
  unfold stage at *
  grind

end Talmud.WildernessPetition
