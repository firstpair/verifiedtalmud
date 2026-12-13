import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Orlah 1:3:3. Rabbi Yohanan transmits Rabbi Yannai’s assertion that needle thickness establishes three years.
MODEL: Model only a sufficient condition for at least three completed years with threshold n and thickness x. Do not infer youth merely from slenderness.
-/
namespace Talmud.NeedleAgeInference
open Catalog

def test (v w : Person) (n x y : Nat) := v=«rabbi-yochanan-b-napacha» ∧ w=«rabbi-yannai» ∧ (n≤x → 3≤y)

theorem criterion (n x y : Nat) (_q : test «rabbi-yochanan-b-napacha» «rabbi-yannai» n x y) (k : y<3) :
    x<n ∧ ¬test «rabbi-yochanan-b-napacha» «rabbi-yannai» n n y := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-yannai»] at * <;> grind

theorem boundary (n x y k : Nat) (_q : test «rabbi-yochanan-b-napacha» «rabbi-yannai» n x y) (h : y<3) :
    ¬test «rabbi-yochanan-b-napacha» «rabbi-yannai» n (x+k) y ↔ n-x≤k := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-yannai»] at * <;> omega

end Talmud.NeedleAgeInference
