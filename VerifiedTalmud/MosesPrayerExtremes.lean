import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 34a:11-12. Rabbi Eliezer appeals to Moses for both long and brief prayer.
MODEL: Use an ordered comparison of lengths with the two precedents as endpoints. No claim of mandatory duration or conversion between words and days.
-/
namespace Talmud.MosesPrayerExtremes
open Catalog

def test (v w : Person) (s l x : Nat) := v=«rabbi-eliezer-b-hyrcanus» ∧ w=«moses» ∧ (s≤x ∧ x≤l)

theorem criterion (s l x y : Nat) (q : test «rabbi-eliezer-b-hyrcanus» «moses» s l x) (h : test «rabbi-eliezer-b-hyrcanus» «moses» s l y) :
    y-x≤l-s := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«moses»] at * <;> grind

theorem boundary (s l x y : Nat) (q : test «rabbi-eliezer-b-hyrcanus» «moses» s l x) (h : test «rabbi-eliezer-b-hyrcanus» «moses» s l y) (k : y-x=l-s) :
    x=s ∧ y=l := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«moses»] at * <;> grind

end Talmud.MosesPrayerExtremes
