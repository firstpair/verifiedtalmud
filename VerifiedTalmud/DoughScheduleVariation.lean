import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 48b:11. Rabbi Akiva challenges Rabban Gamliel about differences in speed, wood and oven heat.
MODEL: Use additive waiting times for preparation, fuel and oven readiness against a common deadline. This tests sensitivity, not a ritual fermentation measure.
-/
namespace Talmud.DoughScheduleVariation
open Catalog

def test (v : Person) (addressed : Person) (prep fuel oven limit : Nat) := v=«rabbi-akiva» ∧ addressed=«rabban-gamliel» ∧ prep+fuel+oven≤limit

theorem criterion (p f o l d : Nat) (h : test «rabbi-akiva» «rabban-gamliel» p f o l) :
    test «rabbi-akiva» «rabban-gamliel» p (f+d) o l ↔ d≤l-(p+f+o) := by
  simp [test,«rabbi-akiva»,«rabban-gamliel»] at * <;> grind

theorem boundary (p f o l d : Nat) (h : d≤p) :
    test «rabbi-akiva» «rabban-gamliel» (p-d) f (o+d) l ↔ test «rabbi-akiva» «rabban-gamliel» p f o l := by
  simp [test,«rabbi-akiva»,«rabban-gamliel»] at * <;> grind

end Talmud.DoughScheduleVariation
