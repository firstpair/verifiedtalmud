import VerifiedTalmud.Catalog

/-!
SOURCE: Rosh Hashanah 32a:20. The Gemara tests three per scriptural corpus against one per corpus in Yoḥanan ben Nuri's statement.
MODEL: Fix one liturgical theme. Compare the two proposed distribution requirements as lower bounds.
-/
namespace Talmud.VerseTriplets
open Catalog

def meets (v : Person) (per : Nat) (a b c : Nat) :=
  v=«rabbi-yohanan-b-nuri» ∧ per≤a ∧ per≤b ∧ per≤c

theorem short (a b c : Nat) (p : a+b+c<9) (h : meets «rabbi-yohanan-b-nuri» 1 a b c) :
    ¬meets «rabbi-yohanan-b-nuri» 3 a b c ∧ 3≤a+b+c := by
  simp [meets] at *; omega

theorem unique (a b c : Nat) (h : a+b+c=9) :
    meets «rabbi-yohanan-b-nuri» 3 a b c ↔ a=3 ∧ b=3 ∧ c=3 := by
  simp [meets]; omega

theorem three (a b c : Nat) (h : a+b+c=3) :
    meets «rabbi-yohanan-b-nuri» 1 a b c ↔ a=1 ∧ b=1 ∧ c=1 := by
  simp [meets]; omega

end Talmud.VerseTriplets
