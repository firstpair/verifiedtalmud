import VerifiedTalmud.Catalog

/-!
SOURCE: Bekhorot 58a:11-14. Rabbi Meir and Rabbi Shimon place the animal tithe boundary on opposite sides of Elul.
MODEL: For two nearby births track whether each falls before Elul and before Tishrei. Combining both same-year tests reconstructs Ben Azzai’s isolation.
-/
namespace Talmud.ElulIsolationDerivation
open Catalog

def test (v : Person) (a b e t : Prop) := (v=«rabbi-meir» ∧ (a ↔ b) ∨ v=«shimon-bar-yochai» ∧ (e ↔ t))

theorem criterion (a b : Prop) :
    test «rabbi-meir» a b True True ∧ test «shimon-bar-yochai» a b True True ↔ (a ↔ b) := by
  simp [test,«rabbi-meir»,«shimon-bar-yochai»] at * <;> grind

theorem boundary (a b e t : Prop) (q : ¬a ∧ e) :
    test «rabbi-meir» a b e t ∧ test «shimon-bar-yochai» a b e t ↔ ¬b ∧ t := by
  simp [test,«rabbi-meir»,«shimon-bar-yochai»] at * <;> grind

end Talmud.ElulIsolationDerivation
