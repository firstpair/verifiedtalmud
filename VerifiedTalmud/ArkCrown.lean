import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 72b:4-5. Rav Yehuda’s account of Bezalel’s outer ark is compared with a second report differing by one handbreadth of thickness.
MODEL: Use tenths and a positive crown smaller than one handbreadth. Model only outer height, treating negligible base thickness as zero.
-/
namespace Talmud.ArkCrown
open Catalog

def height (maker : Person) (thick : Bool) (crown total : Nat) :=
  maker=«betzalel» ∧ 0<crown ∧ crown<10 ∧ total=(if thick then 110 else 100)+crown

theorem identify (a b n : Nat) (x y : Bool) (h : height «betzalel» x a n) (k : height «betzalel» y b n) :
    x=y ∧ a=b := by
  cases x <;> cases y <;> simp [height] at * <;> omega

theorem difference (a b n m : Nat) (h : height «betzalel» false a n) (k : height «betzalel» true b m) :
    m=n+10 ↔ a=b := by
  simp [height] at *; omega

end Talmud.ArkCrown
