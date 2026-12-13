import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 62a:7-11. Rabbi Abba transfers the readings of kindling by Rabbi Yose and Rabbi Natan to bowing, but Rav Yosef suggests an independent source of division.
MODEL: Let k denote division by kindling, b by bowing and d an independent source for division of labors. Test the transfer only without d, always requiring a source of division for the labors.
-/
namespace Talmud.BowingAnalogyObjection
open Catalog

def test (v : Person) (k b d : Prop) := (v=«rabbi-yose-b-chalafta» ∧ ¬k ∨ v=«rabbi-natan-habavli» ∧ k) ∧ (k ∨ d) ∧ (¬d → (k ↔ b))

theorem criterion (k d : Prop) (q : test «rabbi-yose-b-chalafta» k False d) :
    d ∧ test «rabbi-yose-b-chalafta» k True d := by
  simp [test,«rabbi-yose-b-chalafta»,«rabbi-natan-habavli»] at * <;> grind

theorem boundary (k b : Prop) (q : test «rabbi-natan-habavli» k b False) :
    b ∧ ¬test «rabbi-yose-b-chalafta» k b True := by
  simp [test,«rabbi-yose-b-chalafta»,«rabbi-natan-habavli»] at * <;> grind

end Talmud.BowingAnalogyObjection
