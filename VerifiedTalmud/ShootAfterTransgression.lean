import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Orlah 1:5:7. Yose prohibits planting the shoot. Yoḥanan distinguishes what follows planting from what follows grafting.
MODEL: Restrict Yose’s prospective test to planting. In completed batches count permitted outcomes with separate planted and grafted shoots.
-/
namespace Talmud.ShootAfterTransgression
open Catalog

def test (v : Person) (planted grafted permitted : Nat) := v=«rabbi-yose-b-chalafta» ∧ grafted=0 ∧ planted=0 ∧ permitted=0 ∨ v=«rabbi-yochanan-b-napacha» ∧ permitted=planted

theorem criterion (p g k : Nat) (_h : test «rabbi-yochanan-b-napacha» p g k) :
    k=p+g ∧ ¬test «rabbi-yose-b-chalafta» p g k ↔ g=0 ∧ p>0 := by
  simp [test,«rabbi-yose-b-chalafta»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (p g k : Nat) (_h : test «rabbi-yochanan-b-napacha» p g k) (a b : Nat) (_e : a+b=p+g) :
    test «rabbi-yochanan-b-napacha» a b k ↔ g=b := by
  simp [test,«rabbi-yose-b-chalafta»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.ShootAfterTransgression
