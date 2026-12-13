import VerifiedTalmud.Catalog

/-!
SOURCE: Nedarim 57b:3-5. The onion majority rule attributed to Rabbi Yannai is challenged with Rabbi Yoḥanan’s vine example.
MODEL: Restrict to the contrasting cases. Treat growth by two hundred as an exact multiple in the cited example, without unifying the crop rules.
-/
namespace Talmud.GrowthContrast
open Catalog

def test (v : Person) (original growth : Nat) := v=«rabbi-yannai» ∧ original<growth

theorem challenge (n : Nat) :
    (test «rabbi-yannai» n (200*n) ∧ ¬test «rabbi-yochanan-b-napacha» n (200*n)) ↔ n>0 := by
  simp [test,«rabbi-yannai»,«rabbi-yochanan-b-napacha»] at * <;> omega

theorem limit (n k : Nat) (h : 0<n) :
    test «rabbi-yannai» n (200*n+k) ∧ ¬test «rabbi-yochanan-b-napacha» n (200*n) := by
  simp [test,«rabbi-yannai»,«rabbi-yochanan-b-napacha»] at * <;> omega

end Talmud.GrowthContrast
