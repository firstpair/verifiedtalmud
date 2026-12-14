import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Terumot 1:3:3. Rabbi Yohanan treats the ruling on produce at the one-third threshold as unanimous.
MODEL: Normalize full growth to n positive units. Track the prohibited direction from mature enough to less than one-third only.
-/
namespace Talmud.ThirdRipenessAsymmetry
open Catalog

def test (v : Person) (a b n : Nat) := v=«rabbi-yochanan-b-napacha» ∧ (0<n ∧ n≤3*a ∧ 3*b<n)

theorem criterion (a b n : Nat) (h : test «rabbi-yochanan-b-napacha» a b n) :
    b<a ∧ ¬test «rabbi-yochanan-b-napacha» b a n := by
  simp [test] at * <;> grind

theorem boundary (a b n k : Nat) (h : test «rabbi-yochanan-b-napacha» a b n) :
    test «rabbi-yochanan-b-napacha» a (b+k) n ↔ 3*k<n-3*b := by
  simp [test] at * <;> grind

end Talmud.ThirdRipenessAsymmetry
