import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 1:10:1. Yohanan ben Nuri appeals to the majority in the town.
MODEL: Two classes of residents in a fixed population, with strict majority as the reported sufficient criterion.
-/
namespace Talmud.TownMajority
open Catalog

def majority (v : Person) (eligible other : Nat) :=
  v=«rabbi-yohanan-b-nuri» ∧ other<eligible

theorem resistance (a b k : Nat) :
    majority «rabbi-yohanan-b-nuri» a (b+k) ↔ k<a-b := by
  simp [majority]; omega

theorem transfer (a b k : Nat) (h : k≤a) :
    majority «rabbi-yohanan-b-nuri» (a-k) (b+k) ↔ 2*k<a-b := by
  simp [majority]; omega

theorem tie (n : Nat) :
    ¬majority «rabbi-yohanan-b-nuri» n n ∧ majority «rabbi-yohanan-b-nuri» (n+1) n := by
  simp [majority]

end Talmud.TownMajority
