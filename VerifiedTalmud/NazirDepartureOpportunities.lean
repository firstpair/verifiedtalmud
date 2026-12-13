import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nazir 3:5:3. Rabbi Yohanan counts repeated chances to leave while Rabbi Eleazar requires departure and return.
MODEL: With appropriate repeated notice, count opportunities and completed exit-return cycles, assuming each such cycle uses one opportunity. Compare the repeat triggers only.
-/
namespace Talmud.NazirDepartureOpportunities
open Catalog

def test (v : Person) (o c t : Nat) := c≤o ∧ (v=«rabbi-yochanan-b-napacha» ∧ t=o ∨ v=«rabbi-elazar-b-pedat» ∧ t=c)

theorem criterion (o c x y : Nat) (h : test «rabbi-yochanan-b-napacha» o c x) (q : test «rabbi-elazar-b-pedat» o c y) :
    y≤x ∧ x-y=o-c := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-elazar-b-pedat»] at * <;> grind

theorem boundary (o c t : Nat) (q : test «rabbi-yochanan-b-napacha» o c t) :
    test «rabbi-elazar-b-pedat» o c t ↔ c=o := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-elazar-b-pedat»] at * <;> grind

end Talmud.NazirDepartureOpportunities
