import VerifiedTalmud.Catalog

/-!
SOURCE: Rosh Hashanah 18a:2-3. Rabbi Meir’s paired cases contrast outcomes despite like circumstances and prayer in both cases.
MODEL: Test explanatory adequacy within the pair, not a general law of prayer. Equal input to a deterministic explanation must give equal response. Compare the common prayer indicator to differing completion flags.
-/
namespace Talmud.PairedPrayerExplanation
open Catalog

def test (v : Person) (p q a b : Prop) := v=«rabbi-meir» ∧ (((p ↔ q) → (a ↔ b)))

theorem criterion (p q : Prop) :
    test «rabbi-meir» p q True False ↔ ¬(p ↔ q) := by
  simp [test] at * <;> grind

theorem boundary (a b : Prop) :
    ¬test «rabbi-meir» True True a b ↔ test «rabbi-meir» True False a b ∧ ¬(a ↔ b) := by
  simp [test] at * <;> grind

end Talmud.PairedPrayerExplanation
