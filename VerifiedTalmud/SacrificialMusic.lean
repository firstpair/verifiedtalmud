import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 50b:2. Rav Yosef confines the dispute about instrumental song to the offering and distinguishes the celebration.
MODEL: Compare two proposed premises about the essence of song. Ignore other festival restrictions.
-/
namespace Talmud.SacrificialMusic
open Catalog

def test (v : Person) (sacrifice instrumental : Prop) := v=«rav-yosef-b-chiyya» ∧ sacrifice ∧ instrumental

theorem scope (s : Prop) :
    (test «rav-yosef-b-chiyya» s True ↔ test «rav-yosef-b-chiyya» s False) ↔ ¬s := by
  simp [test] at * <;> grind

theorem inverse (s i : Prop) (h : ¬test «rav-yosef-b-chiyya» s i) (k : s) :
    ¬i ∧ test «rav-yosef-b-chiyya» s (¬i) := by
  simp [test] at * <;> grind

end Talmud.SacrificialMusic
