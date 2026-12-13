import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 5a:14. Rabbi Yohanan distinguishes receipt in place from receipt after the receiver moves.
MODEL: Aggregate independent otherwise identical cases. Count changed positions m and unchanged positions s and corresponding liable outcomes l among t total throws.
-/
namespace Talmud.ReceiverMotionCounting
open Catalog

def test (v : Person) (m s l t : Nat) := v=«rabbi-yochanan-b-napacha» ∧ (m+s=t ∧ l=s)

theorem criterion (m s l t : Nat) (q : test «rabbi-yochanan-b-napacha» m s l t) :
    t-l=m ∧ (l=t ↔ m=0) := by
  simp [test] at * <;> grind

theorem boundary (m s l t x y : Nat) (q : test «rabbi-yochanan-b-napacha» m s l t) (h : test «rabbi-yochanan-b-napacha» x y y t) :
    (x<m ↔ l<y) ∧ (x≤m → y-l=m-x) := by
  simp [test] at * <;> grind

end Talmud.ReceiverMotionCounting
