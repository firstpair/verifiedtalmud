import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 106a:15-17. Rav Hisda and Rava locate the dispute in different permissions about the courtyard and mixing obligations with gifts.
MODEL: Track the Sages’ mundane-entry permission and their mixing permission. Rabbi’s prohibitions are held fixed within each report. The first report is silent on mixing.
-/
namespace Talmud.CourtyardMixingAlternatives
open Catalog

def test (v : Person) (e m : Prop) := v=«rav-chisda» ∧ e ∨ v=«rava» ∧ ¬e ∧ m

theorem criterion (e m : Prop) :
    test «rav-chisda» e m ∨ test «rava» e m ↔ e ∨ m := by
  simp [test,«rav-chisda»,«rava»] at * <;> grind

theorem boundary (e m : Prop) (h : test «rava» e m) :
    ¬test «rav-chisda» e m ∧ test «rav-chisda» (¬e) m ∧ ¬test «rava» e (¬m) := by
  simp [test,«rav-chisda»,«rava»] at * <;> grind

end Talmud.CourtyardMixingAlternatives
