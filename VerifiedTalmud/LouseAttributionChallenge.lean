import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 107b:5. Rav Yosef objects that Rabbi Eliezer is not singled out by liability for reproducing creatures.
MODEL: Use the passage’s categories, without endorsing its biology. Model the sages’ liability as reported by Rav Yosef against Rabbi Eliezer’s inclusive rule for the cases compared.
-/
namespace Talmud.LouseAttributionChallenge
open Catalog

def test (v : Person) (p : Prop) := v=«rabbi-eliezer-b-hyrcanus» ∨ v=«rav-yosef-b-chiyya» ∧ p

theorem criterion (p q : Prop) :
    (test «rav-yosef-b-chiyya» p ↔ test «rabbi-eliezer-b-hyrcanus» p) ∧ ¬(test «rav-yosef-b-chiyya» q ↔ test «rabbi-eliezer-b-hyrcanus» q) ↔ p ∧ ¬q := by
  simp [test,«rav-yosef-b-chiyya»,«rabbi-eliezer-b-hyrcanus»] at * <;> grind

theorem boundary (p q : Prop) :
    ((test «rav-yosef-b-chiyya» p → test «rav-yosef-b-chiyya» q) ∧ test «rabbi-eliezer-b-hyrcanus» p ∧ test «rabbi-eliezer-b-hyrcanus» q) ↔ (¬p ∨ q) := by
  simp [test,«rav-yosef-b-chiyya»,«rabbi-eliezer-b-hyrcanus»] at * <;> grind

end Talmud.LouseAttributionChallenge
