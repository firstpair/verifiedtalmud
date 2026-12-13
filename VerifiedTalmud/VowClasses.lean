import VerifiedTalmud.Catalog

/-!
SOURCE: Nedarim 89b:2. Rav reports the Sages’ three classes of upheld vows.
MODEL: Treat adulthood, orphanhood and legal orphanhood during the father’s lifetime as sufficient labels. Do not presume a partition.
-/
namespace Talmud.VowClasses
open Catalog

def test (v : Person) (adult orphan legal : Prop) := v=«rav» ∧ (adult ∨ orphan ∨ legal)

theorem necessary (a o l : Prop) :
    (test «rav» a o l ∧ ¬test «rav» a o False) ↔ l ∧ ¬a ∧ ¬o := by
  simp [test] at * <;> grind

theorem overlap (a o l : Prop) :
    (test «rav» False o l ∧ test «rav» a False l ∧ test «rav» a o False) ↔ (a ∧ o) ∨ (o ∧ l) ∨ (a ∧ l) := by
  simp [test] at * <;> grind

end Talmud.VowClasses
