import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 7:1:4. Huna allows three separately eating diners who join. Ḥisda requires them to come from three groups.
MODEL: Index original groups and consider only three diners now assembled, ignoring further qualifications.
-/
namespace Talmud.SeparateDinerOrigins
open Catalog

def test (v : Person) (first second third : Nat) := v=«rav-huna» ∨ v=«rav-chisda» ∧ first≠second ∧ first≠third ∧ second≠third

theorem criterion (a b c : Nat) :
    test «rav-huna» a b c ∧ ¬test «rav-chisda» a b c ↔ a=b ∨ a=c ∨ b=c := by
  simp [test,«rav-huna»,«rav-chisda»] at * <;> grind

theorem boundary (a b c : Nat) (_h : a≠b) :
    test «rav-chisda» a b c ↔ c≠a ∧ c≠b := by
  simp [test,«rav-huna»,«rav-chisda»] at * <;> grind

end Talmud.SeparateDinerOrigins
