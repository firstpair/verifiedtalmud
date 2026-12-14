import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 7a:9. Rabbi Yishmael uses the injured party’s best field while Rabbi Akiva uses the liable party’s.
MODEL: Compare explicit benchmarks in a common ordinal quality scale, ignoring stock constraints and other ways of paying.
-/
namespace Talmud.TwoBestLandBenchmarks
open Catalog

def test (v : Person) (i l q : Nat) := v=«rabbi-yishmael-b-elisha» ∧ i≤q ∨ v=«rabbi-akiva» ∧ l≤q

theorem criterion (i l q : Nat) :
    test «rabbi-yishmael-b-elisha» i l q ∧ ¬test «rabbi-akiva» i l q ↔ i≤q ∧ q<l := by
  simp [test,«rabbi-yishmael-b-elisha»,«rabbi-akiva»] at * <;> grind

theorem boundary (i l q : Nat) :
    test «rabbi-yishmael-b-elisha» i l q ∧ test «rabbi-akiva» i l q ↔ max i l≤q := by
  simp [test,«rabbi-yishmael-b-elisha»,«rabbi-akiva»] at * <;> grind

end Talmud.TwoBestLandBenchmarks
