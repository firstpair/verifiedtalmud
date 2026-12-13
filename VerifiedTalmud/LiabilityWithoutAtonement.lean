import VerifiedTalmud.Catalog

/-!
SOURCE: Keritot 22a:17. Rabbi Elazar says Rabbi Yehuda agrees that exudate does not atone although he imposes liability for consuming it.
MODEL: Focus on exudate and life blood. Require atonement exactly for life blood, and liability in the exudate case, leaving the other liability unconstrained.
-/
namespace Talmud.LiabilityWithoutAtonement
open Catalog

def test (v w : Person) (l a c : Prop) := v=«rabbi-elazar-b-pedat» ∧ w=«rabbi-yehudah-b-ilai» ∧ ((a ↔ l) ∧ (¬l → c))

theorem criterion (l a : Prop) :
    (test «rabbi-elazar-b-pedat» «rabbi-yehudah-b-ilai» l a True ∧ ¬test «rabbi-elazar-b-pedat» «rabbi-yehudah-b-ilai» l a False) ↔ ¬l ∧ ¬a := by
  simp [test,«rabbi-elazar-b-pedat»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem boundary (l a c : Prop) (h : test «rabbi-elazar-b-pedat» «rabbi-yehudah-b-ilai» l a c) :
    (c → a) ↔ l := by
  simp [test,«rabbi-elazar-b-pedat»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.LiabilityWithoutAtonement
