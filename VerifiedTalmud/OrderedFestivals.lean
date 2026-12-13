import VerifiedTalmud.Catalog

/-!
SOURCE: Rosh Hashanah 4a:14. Simeon ben Yoḥai begins the ordered festival cycle at Passover.
MODEL: Index successive festivals from Passover at zero. Count from the first festival after the vow through the first complete ordered cycle.
-/
namespace Talmud.OrderedFestivals
open Catalog

def count (v : Person) (n : Nat) :=
  if v=«shimon-bar-yochai» then 3+((3-n%3)%3) else 3

theorem bounds (n : Nat) :
    3≤count «shimon-bar-yochai» n ∧ count «shimon-bar-yochai» n≤5 := by
  simp [count]; omega

theorem completion (n : Nat) :
    (n+count «shimon-bar-yochai» n)%3=0 := by
  simp [count]; omega

theorem leastCount (n k : Nat) (h : 3≤k) (p : (n+k)%3=0) :
    count «shimon-bar-yochai» n≤k := by
  simp [count]; omega

end Talmud.OrderedFestivals
