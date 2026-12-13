import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 1:9:3. Yoḥanan recounts gaps reduced to less than ten. Zeira excludes symbolic closure above ten on the Sabbath.
MODEL: Compare the reported strict endpoint with merely escaping the stated exclusion. Use whole cubits and do not infer that ten always suffices.
-/
namespace Talmud.NagnigarGapReduction
open Catalog

def test (v : Person) (gap filled : Nat) := filled≤gap ∧ (v=«rabbi-yochanan-b-napacha» ∧ gap-filled<10 ∨ v=«rav-zera» ∧ gap-filled≤10)

theorem criterion (g f : Nat) (_h : 10<g) :
    test «rav-zera» g f ∧ ¬test «rabbi-yochanan-b-napacha» g f ↔ f=g-10 := by
  simp [test,«rabbi-yochanan-b-napacha»,«rav-zera»] at * <;> grind

theorem boundary (g f : Nat) (_h : 10<g) (_k : f<g) :
    test «rabbi-yochanan-b-napacha» g (f+1) ↔ test «rav-zera» g f := by
  simp [test,«rabbi-yochanan-b-napacha»,«rav-zera»] at * <;> grind

end Talmud.NagnigarGapReduction
