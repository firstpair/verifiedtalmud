import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 132b:7-8. Rav Nahman and Rav Hisda distinguish a produce share from a share of the underlying property.
MODEL: The two equal principal shares exhaust the estate. Track the wife’s third against a separate produce total. No valuation ratio is assumed between produce and land.
-/
namespace Talmud.DaughterHalvesFruitThird
open Catalog

def test (v w : Person) (x y p f t : Nat) := v=«rav-nachman-b-yaakov» ∧ w=«rav-chisda» ∧ (x=y ∧ x+y=p ∧ 3*t=f)

theorem criterion (x y p f t : Nat) (h : test «rav-nachman-b-yaakov» «rav-chisda» x y p f t) :
    (x+y+t=p ↔ f=0) ∧ f-t=2*t := by
  simp [test,«rav-nachman-b-yaakov»,«rav-chisda»] at * <;> grind

theorem boundary (x y p f t : Nat) (h : test «rav-nachman-b-yaakov» «rav-chisda» x y p f t) (q : p=f) :
    3*t=2*x ∧ ((x-t)+(y-t)=t) := by
  simp [test,«rav-nachman-b-yaakov»,«rav-chisda»] at * <;> omega

end Talmud.DaughterHalvesFruitThird
