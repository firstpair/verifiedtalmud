import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 75a:14. Rabbi Miasha includes both birth in Zion and longing to see Zion.
MODEL: Count disjoint groups of natives, aspiring nonnatives and others. Distinguish the interpretive extension from birthplace.
-/
namespace Talmud.ZionBirthExtension
open Catalog

def test (v : Person) (native aspiring total : Nat) := v=«rabbi-miasha-b-b-r-yehoshua» ∧ total=native+aspiring

theorem criterion (n a t : Nat) (h : test «rabbi-miasha-b-b-r-yehoshua» n a t) :
    n+n<t ↔ n<a := by
  simp [test] at * <;> grind

theorem boundary (n a t k : Nat) (h : test «rabbi-miasha-b-b-r-yehoshua» n a t) (q : k≤a) :
    test «rabbi-miasha-b-b-r-yehoshua» (n+k) (a-k) t := by
  simp [test] at * <;> grind

end Talmud.ZionBirthExtension
