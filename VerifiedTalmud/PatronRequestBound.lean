import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 9:1:21. Rabbi Pinhas transmits Rabbi Zeira’s contrast of a human patron’s impatience with continued divine reception.
MODEL: Illustrate the homily with a hypothetical finite tolerance n for repeated requests. Let d select the unlimited case and r record reception after k requests. No literal cutoff is proposed.
-/
namespace Talmud.PatronRequestBound
open Catalog

def test (v w : Person) (d r : Prop) (n k : Nat) := v=«rabbi-pinchas» ∧ w=«rav-zera» ∧ ((r ↔ d ∨ k≤n))

theorem criterion (n k : Nat) :
    test «rabbi-pinchas» «rav-zera» True True n k ∧ test «rabbi-pinchas» «rav-zera» False False n k ↔ n<k := by
  simp [test,«rabbi-pinchas»,«rav-zera»] at * <;> grind

theorem boundary (n k x : Nat) (h : test «rabbi-pinchas» «rav-zera» False True n k) :
    test «rabbi-pinchas» «rav-zera» False False n (k+x) ↔ n-k<x := by
  simp [test,«rabbi-pinchas»,«rav-zera»] at * <;> grind

end Talmud.PatronRequestBound
