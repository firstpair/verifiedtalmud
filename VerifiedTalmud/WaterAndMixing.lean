import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 18a:2-4. Rabbi counts adding water while Rabbi Yose son of Rabbi Yehuda requires mixing in the cited second baraita.
MODEL: Use the cited material without deciding between ash and earth. Distinguish the direct report from its extension to ink.
-/
namespace Talmud.WaterAndMixing
open Catalog

def test (v : Person) (water mixed : Prop) := water ∧ (v=«rabi» ∨ mixed)

theorem contrast (w m : Prop) :
    test «rabi» w m ∧ ¬test «rabbi-yose-b-yehudah» w m ↔ w ∧ ¬m := by
  simp [test,«rabi»,«rabbi-yose-b-yehudah»] at * <;> grind

theorem transfer (w m kneadable : Prop) (h : test «rabi» w m) :
    (¬test «rabbi-yose-b-yehudah» w (m ∨ ¬kneadable)) ↔ ¬m ∧ kneadable := by
  simp [test,«rabi»,«rabbi-yose-b-yehudah»] at * <;> grind

end Talmud.WaterAndMixing
