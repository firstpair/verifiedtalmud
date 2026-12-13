import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kilayim 2:8:4. Rabbi Zeira attributes to Rabbi Yohanan a seven-handbreadth layout with two edge strips sharing five central units.
MODEL: Require positive edges each counting six with a common interior.
-/
namespace Talmud.SevenWidthSharing
open Catalog

def test (v w : Person) (l r c : Nat) := v=«rav-zera» ∧ w=«rabbi-yochanan-b-napacha» ∧ (0<l ∧ 0<r ∧ l+c=6 ∧ r+c=6)

theorem criterion (l r c : Nat) (h : test «rav-zera» «rabbi-yochanan-b-napacha» l r c) :
    7≤l+r+c ∧ l=r := by
  simp [test,«rav-zera»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (l r c : Nat) (h : test «rav-zera» «rabbi-yochanan-b-napacha» l r c) :
    l+r+c=7 ↔ c=5 ∧ l=1 ∧ r=1 := by
  simp [test,«rav-zera»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.SevenWidthSharing
