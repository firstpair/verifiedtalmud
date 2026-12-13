import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 36a:10-11. Rabbi Shimon and Rabbi Ḥiyya reach different intermediate evaluations but both oppose burning against Rabbi Judah HaNasi.
MODEL: Compare the action recommended by each view. Represent suspension by neither eating nor burning.
-/
namespace Talmud.BurningConsensus
open Catalog

def test (v : Person) (eat burn : Prop) := (eat ↔ v=«shimon-bar-yochai») ∧ (burn ↔ v=«rabi»)

theorem majority (a b c d e f : Prop) (h : test «shimon-bar-yochai» a b) (k : test «rabbi-chiyya» c d) (x : test «rabi» e f) :
    ¬((b ∧ d) ∨ (b ∧ f) ∨ (d ∧ f)) ∧ ¬((a ∧ c) ∨ (a ∧ e) ∨ (c ∧ e)) := by
  simp [test,«shimon-bar-yochai»,«rabbi-chiyya»,«rabi»] at * <;> grind

theorem distinction (a b c d : Prop) (h : test «shimon-bar-yochai» a b) (k : test «rabbi-chiyya» c d) :
    (b ↔ d) ∧ ¬(a ↔ c) := by
  simp [test,«shimon-bar-yochai»,«rabbi-chiyya»,«rabi»] at * <;> grind

end Talmud.BurningConsensus
