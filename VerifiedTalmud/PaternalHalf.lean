import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 18a:5-8. Rav explains the claimed debt to the father through a son’s demand, clarified as that of a legally adult son.
MODEL: Model the partial admission prerequisite alone. Do not identify the disputed namesake Rabbi Eliezer ben Yaakov or resolve the objection.
-/
namespace Talmud.PaternalHalf
open Catalog

def test (v : Person) (adult : Prop) (claim repaid : Nat) := v=«rav» ∧ adult ∧ 0<repaid ∧ repaid<claim

theorem half (a : Prop) (n : Nat) :
    test «rav» a (2*n) n ↔ a ∧ 0<n := by
  simp [test] at * <;> grind

theorem exchange (a : Prop) (c r : Nat) (h : r≤c) :
    test «rav» a c r ↔ test «rav» a c (c-r) := by
  simp [test] at * <;> grind

end Talmud.PaternalHalf
