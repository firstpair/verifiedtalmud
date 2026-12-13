import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 75a:17. Rabbi Ḥama counts ten canopies for Adam. Mar Zutra counts eleven using the introductory phrase. Rabbi Yoḥanan takes gold’s final place to indicate lowest rank.
MODEL: Assume one rank per counted canopy, with gold still last if the additional reference is counted before it. Compare the numbers ranked ahead of gold.
-/
namespace Talmud.EdenCanopyPacking
open Catalog

def test (v : Person) (judge : Person) (ahead total : Nat) := judge=«rabbi-yochanan-b-napacha» ∧ ahead+1=total ∧ (v=«rabbi-hama-b-r-hanina» ∧ total=10 ∨ v=«mar-zutra» ∧ total=11)

theorem criterion (a b x y : Nat) (h : test «rabbi-hama-b-r-hanina» «rabbi-yochanan-b-napacha» a x) (k : test «mar-zutra» «rabbi-yochanan-b-napacha» b y) :
    b=a+1 ∧ y=x+1 ∧ b=x := by
  simp [test,«rabbi-hama-b-r-hanina»,«mar-zutra»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (a b x y k : Nat) (h : test «rabbi-hama-b-r-hanina» «rabbi-yochanan-b-napacha» a x) (q : test «mar-zutra» «rabbi-yochanan-b-napacha» b y) :
    (a<k ∧ k≤b) ↔ k=10 := by
  simp [test,«rabbi-hama-b-r-hanina»,«mar-zutra»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.EdenCanopyPacking
