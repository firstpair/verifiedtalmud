import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 2:4:10. In the alternative account Rabbi Elazar asks Rabbi Yoḥanan how a ninth secondary case fits a list of eight. Several instances fall under a common heading.
MODEL: Use the numerical question in this report only. Group cases by counting the number of additional instances beyond each heading’s first example.
-/
namespace Talmud.SecondaryCategoryCount
open Catalog

def test (v : Person) (addressed : Person) (examples repeats : Nat) := v=«rabbi-elazar-b-pedat» ∧ addressed=«rabbi-yochanan-b-napacha» ∧ repeats≤examples ∧ examples-repeats=8

theorem criterion (r : Nat) :
    test «rabbi-elazar-b-pedat» «rabbi-yochanan-b-napacha» 9 r ↔ r=1 := by
  simp [test,«rabbi-elazar-b-pedat»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (e r a b : Nat) (h : test «rabbi-elazar-b-pedat» «rabbi-yochanan-b-napacha» e r) :
    test «rabbi-elazar-b-pedat» «rabbi-yochanan-b-napacha» (e+a) (r+b) ↔ a=b := by
  simp [test,«rabbi-elazar-b-pedat»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.SecondaryCategoryCount
