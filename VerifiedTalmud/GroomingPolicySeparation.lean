import VerifiedTalmud.Catalog

/-!
SOURCE: Beitzah 23a:13-14. Rabbi Yehuda and Rabbi Elazar ben Azarya differ on unintended consequences, while the Rabbis add a preventive decree.
MODEL: Use b for permitting brushing and c for permitting combing. The anonymous Rabbis’ policy forbids both. Measure distinction by the decisions, not motivations.
-/
namespace Talmud.GroomingPolicySeparation
open Catalog

def test (v : Person) (b c : Prop) := (v=«rabbi-yehudah-b-ilai» ∧ b ∧ ¬c) ∨ (v=«rabbi-elazar-b-azaryah» ∧ b ∧ c)

theorem criterion (b c : Prop) :
    (test «rabbi-yehudah-b-ilai» b c ∨ test «rabbi-elazar-b-azaryah» b c ∨ (¬b ∧ ¬c)) ↔ (c → b) := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-elazar-b-azaryah»] at * <;> grind

theorem boundary (b c : Prop) (q : test «rabbi-yehudah-b-ilai» b c ∨ test «rabbi-elazar-b-azaryah» b c ∨ (¬b ∧ ¬c)) :
    test «rabbi-yehudah-b-ilai» b c ↔ ¬(b ↔ c) := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-elazar-b-azaryah»] at * <;> grind

end Talmud.GroomingPolicySeparation
