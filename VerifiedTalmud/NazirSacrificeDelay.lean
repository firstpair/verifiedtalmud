import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nazir 2:9:2. Rabbi Eleazar and Rabbi Yose bar Hanina require the sacrificial conclusion before the period for the son begins when the first count is complete.
MODEL: Assume the first count ends at c, the concluding rite follows after r, and the son’s birth occurs at b. Model just the two lower bounds on any proposed start t.
-/
namespace Talmud.NazirSacrificeDelay
open Catalog

def test (v w : Person) (c r b t : Nat) := v=«rabbi-elazar-b-pedat» ∧ w=«rabbi-yose-b-chanina» ∧ (b≤t ∧ c+r≤t)

theorem criterion (c r b t : Nat) (q : c≤t) :
    test «rabbi-elazar-b-pedat» «rabbi-yose-b-chanina» c r b t ↔ b≤t ∧ r≤t-c := by
  simp [test,«rabbi-elazar-b-pedat»,«rabbi-yose-b-chanina»] at * <;> grind

theorem boundary (c r b : Nat) :
    test «rabbi-elazar-b-pedat» «rabbi-yose-b-chanina» c r b (max c b) ↔ r=0 ∨ c+r≤b := by
  simp [test,«rabbi-elazar-b-pedat»,«rabbi-yose-b-chanina»] at * <;> grind

end Talmud.NazirSacrificeDelay
