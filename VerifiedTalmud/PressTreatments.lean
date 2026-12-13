import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 74b:1. Rabbi Judah HaNasi allows cleansing the wooden press where the Sages require removal of pitch.
MODEL: Stone, wood and earthenware only. Compare ordinary cleansing alone using the Sages’ stricter treatment as a second diagnostic test.
-/
namespace Talmud.PressTreatments
open Catalog

def test (v : Person) (stone wood : Prop) := v=«rabi» ∧ (stone ∨ wood)

theorem gap (s w : Prop) (h : ¬(s ∧ w)) :
    (test «rabi» s w ∧ ¬s) ↔ w := by
  simp [test] at * <;> grind

theorem identify (s w a b : Prop) (h : ¬(s ∧ w)) (k : ¬(a ∧ b)) (m : s ↔ a) (n : test «rabi» s w ↔ test «rabi» a b) :
    w ↔ b := by
  simp [test] at * <;> grind

end Talmud.PressTreatments
