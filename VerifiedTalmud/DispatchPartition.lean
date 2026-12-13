import VerifiedTalmud.Catalog

/-!
SOURCE: Rosh Hashanah 21b:3. Abaye distinguishes dispatch before proclamation from dispatch requiring the court's word.
MODEL: Among the six missions two are Nisan and Tishrei. k confirmed special months and ordinary missions otherwise ready to go.
-/
namespace Talmud.DispatchPartition
open Catalog

def ready (v : Person) (total special confirmed : Nat) :=
  if v=«abaye» then total-special+confirmed else 0

theorem complement (n s k : Nat) (h : s≤n) (p : k≤s) :
    n-ready «abaye» n s k = s-k ∧ ready «abaye» n s k ≤ n := by
  simp [ready]; omega

theorem reconstruct (n s k : Nat) (h : s≤n) :
    ready «abaye» n s k = n ↔ k=s := by
  simp [ready]; omega

theorem actual (k : Nat) (h : k≤2) :
    4≤ready «abaye» 6 2 k ∧ ready «abaye» 6 2 k≤6 ∧
    (ready «abaye» 6 2 k=4 ↔ k=0) := by
  simp [ready]; omega

end Talmud.DispatchPartition
