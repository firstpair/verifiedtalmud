import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Terumot 11:2:4. Rabbi Nathan confines Rabbi Eliezer’s position to an admixture and contrasts the Sages’ majority test.
MODEL: For positive amounts d of drink and f of the original liquid, compare affirmative classification under the two accounts. Omit ties from the disagreement as no tie ruling is given.
-/
namespace Talmud.AddedDrinkMajority
open Catalog

def test (v w : Person) (d f : Nat) := v=«rabbi-natan-habavli» ∧ w=«rabbi-eliezer-b-hyrcanus» ∧ (0<d ∧ 0<f ∧ d≠f ∧ ¬(f<d))

theorem criterion (d f : Nat) :
    test «rabbi-natan-habavli» «rabbi-eliezer-b-hyrcanus» d f ↔ 0<d ∧ 2*d<d+f := by
  simp [test,«rabbi-natan-habavli»,«rabbi-eliezer-b-hyrcanus»] at * <;> grind

theorem boundary (d f k : Nat) (q : test «rabbi-natan-habavli» «rabbi-eliezer-b-hyrcanus» d f) :
    ¬test «rabbi-natan-habavli» «rabbi-eliezer-b-hyrcanus» (d+k) f ↔ f-d≤k := by
  simp [test,«rabbi-natan-habavli»,«rabbi-eliezer-b-hyrcanus»] at * <;> grind

end Talmud.AddedDrinkMajority
