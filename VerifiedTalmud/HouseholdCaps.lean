import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 44a:6-8. Rabbi Yoḥanan limits levirate marriage to one house. The next arguments exclude two releases and then a mixed procedure.
MODEL: Count the two kinds of completed procedures within the single household. Do not identify Mar Zutra bar Toviya with his patronymic.
-/
namespace Talmud.HouseholdCaps
open Catalog

def test (v : Person) (marriages releases : Nat) := v=«rabbi-yochanan-b-napacha» ∧ marriages≤1 ∧ releases≤1

theorem loophole (m r : Nat) :
    test «rabbi-yochanan-b-napacha» m r ∧ 1<m+r ↔ m=1 ∧ r=1 := by
  simp [test] at * <;> omega

theorem closure (m r : Nat) :
    test «rabbi-yochanan-b-napacha» m r ∧ (0<m → r=0) ↔ m+r≤1 := by
  simp [test] at * <;> omega

end Talmud.HouseholdCaps
