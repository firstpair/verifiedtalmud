import VerifiedTalmud.Catalog

/-!
SOURCE: Bekhorot 41a:8-10. The answer distinguishes three textual uses of garav rather than treating exterior moisture as decisive.
MODEL: Restrict to the three described combinations of inner and outer dryness, with healing assigned only to the wholly moist case. This classifies the reported descriptions alone.
-/
namespace Talmud.MoistureCounterexample
open Catalog

def test (i o h : Prop) := (o → i) ∧ (h ↔ ¬i ∧ ¬o)

theorem criterion (i o : Prop) :
    test i o False ∧ ¬o ↔ i ∧ ¬o := by
  simp [test] at * <;> grind

theorem boundary (o h : Prop) :
    test True o h ∧ test False o (¬h) ↔ ¬o ∧ ¬h := by
  simp [test] at * <;> grind

end Talmud.MoistureCounterexample
