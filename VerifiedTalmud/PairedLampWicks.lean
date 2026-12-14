import VerifiedTalmud.Catalog

/-!
SOURCE: Beitzah 32b:1. Rabbi Hiyya’s two-lamp case answers the objection that merely using fire still makes a utensil.
MODEL: Count paired lightings from single long wicks and compare the resulting separate wicks with ordinary single-wick lightings. Assume no losses or other cutting. The practical ruling is not generalized.
-/
namespace Talmud.PairedLampWicks
open Catalog

def test (v : Person) (p s l : Nat) := v=«rabbi-chiyya» ∧ (l=2*p+s)

theorem criterion (p s l : Nat) (h : test «rabbi-chiyya» p s l) :
    l-(p+s)=p ∧ l%2=s%2 := by
  simp [test] at * <;> grind

theorem boundary (p s l u : Nat) (h : test «rabbi-chiyya» p s l) (q : p+s=u) :
    p=l-u ∧ s=2*u-l := by
  simp [test] at * <;> grind

end Talmud.PairedLampWicks
