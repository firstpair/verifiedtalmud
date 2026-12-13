import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Rosh Hashanah 4:9:1-3. Rabbi Eleazar specifies an older participant on New Year coinciding with Sabbath. The Mishnah excludes fulfillment through practice for blower and hearer.
MODEL: Test a mixed inventory of hearings within that setting only. Count nonpractice hearings as candidates, without claiming sufficiency or deciding who may practice.
-/
namespace Talmud.PracticeHearing
open Catalog

def test (v : Person) (older sabbath : Prop) (practice total : Nat) := v=«rabbi-elazar-b-pedat» ∧ older ∧ sabbath ∧ practice≤total

theorem shortage (p t n : Nat) (h : test «rabbi-elazar-b-pedat» True True p t) :
    t-p<n ↔ t<p+n := by
  simp [test] at * <;> omega

theorem append (p t k : Nat) (h : test «rabbi-elazar-b-pedat» True True p t) :
    test «rabbi-elazar-b-pedat» True True (p+k) (t+k) ∧ (t+k)-(p+k)=t-p := by
  simp [test] at * <;> omega

end Talmud.PracticeHearing
