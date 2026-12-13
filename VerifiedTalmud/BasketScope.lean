import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kiddushin 2:6:2. Hiyya bar Abba derives several principles from five recipients including two sisters. Separate exclusion of the sisters from validity for the others.
MODEL: One incompatible pair, and one shared flag for all remaining conditions.
-/
namespace Talmud.BasketScope
open Catalog

def count (v : Person) (n : Nat) (others : Bool) :=
  if v=«rabbi-chiyya-b-abba» ∧ others then n-2 else 0

theorem distinguish (n : Nat) :
    count «rabbi-chiyya-b-abba» n true ≠ count «rabbi-chiyya-b-abba» n false ↔ 2<n := by
  simp [count]; omega

theorem recover (k : Nat) (p : Bool) :
    count «rabbi-chiyya-b-abba» k p = 3 ↔ k=5 ∧ p=true := by
  cases p <;> simp [count] <;> omega

end Talmud.BasketScope
