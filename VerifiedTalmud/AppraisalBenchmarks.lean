import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 49b:1. Rabbi Yishmael takes the injured party’s best field and Rabbi Akiva the injurer’s.
MODEL: Compare quality benchmarks on one scale, without inferring which assets can be seized.
-/
namespace Talmud.AppraisalBenchmarks
open Catalog

def test (v : Person) (victim debtor grade : Nat) := (if v=«rabbi-yishmael-b-elisha» then victim else debtor) ≤ grade

theorem gap (a b g : Nat) :
    (test «rabbi-yishmael-b-elisha» a b g ∧ ¬test «rabbi-akiva» a b g) ↔ a≤g ∧ g<b := by
  simp [test,«rabbi-yishmael-b-elisha»,«rabbi-akiva»] at * <;> omega

theorem tight (a b g : Nat) :
    (test «rabbi-yishmael-b-elisha» a b g ∧ test «rabbi-akiva» a b g) ↔ max a b≤g := by
  simp [test,«rabbi-yishmael-b-elisha»,«rabbi-akiva»] at * <;> omega

end Talmud.AppraisalBenchmarks
