import VerifiedTalmud.Catalog

/-!
SOURCE: Temurah 11b:8-10. The reconstructed baraita reads Rabbi Yehuda as conceding Rabbi Yose’s conclusion on a life-essential limb.
MODEL: Compare the two readings of the disputed attribution only. Let r mark reconstruction, l essential status and x extension of sanctity to the whole. The rejected reading models dissent also in the essential case.
-/
namespace Talmud.LimbSanctityConcession
open Catalog

def test (v : Person) (r l x : Prop) := (v=«rabbi-yehudah-b-ilai» ∧ (x ↔ r ∧ l)) ∨ (v=«rabbi-yose-b-chalafta» ∧ x)

theorem criterion (r l x : Prop) :
    test «rabbi-yehudah-b-ilai» r l x ∧ test «rabbi-yose-b-chalafta» r l x ↔ r ∧ l ∧ x := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-yose-b-chalafta»] at * <;> grind

theorem boundary (l x : Prop) :
    test «rabbi-yehudah-b-ilai» True l x ∧ test «rabbi-yehudah-b-ilai» False l x ↔ ¬l ∧ ¬x := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-yose-b-chalafta»] at * <;> grind

end Talmud.LimbSanctityConcession
