import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 147a:9-10. Rav Dimi’s version pairs Yehoshua ben Zeruz with Rabbi Meir. Ravin substitutes Yehoshua ben Kefusai and Rabbi Akiva. Both describe lowering the cloak.
MODEL: Analyze only these two narratives, leaving the subsequent inquiry version separate. The two switches stand for the first speaker and authority respectively.
-/
namespace Talmud.CloakReportAlternatives
open Catalog

def test (v : Person) (zeruz meir lowered : Prop) := lowered ∧ (v=«rav-dimi» ∧ zeruz ∧ meir ∨ v=«ravin» ∧ ¬zeruz ∧ ¬meir)

theorem criterion (z m l : Prop) :
    test «rav-dimi» z m l ∨ test «ravin» z m l ↔ l ∧ (z ↔ m) := by
  simp [test,«rav-dimi»,«ravin»] at * <;> grind

theorem boundary (z m : Prop) :
    (test «rav-dimi» z m True ∨ test «ravin» z m True) ↔ (test «rav-dimi» (¬z) (¬m) True ∨ test «ravin» (¬z) (¬m) True) := by
  simp [test,«rav-dimi»,«ravin»] at * <;> grind

end Talmud.CloakReportAlternatives
