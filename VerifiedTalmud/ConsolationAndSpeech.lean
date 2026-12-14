import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 6b:14-17. Rav Pappa locates the reward of mourning attendance in silence and Rav Ashi that of weddings in words.
MODEL: Imagine choosing whether to speak on each occasion. Test the two specified actions without equating silence at a wedding with misconduct.
-/
namespace Talmud.ConsolationAndSpeech
open Catalog

def test (v : Person) (m s : Prop) := (v=«rav-pappa» ∧ m ∧ ¬s) ∨ (v=«rav-ashi» ∧ ¬m ∧ s)

theorem criterion (s t : Prop) :
    test «rav-pappa» True s ∧ test «rav-ashi» False t ↔ ¬s ∧ t := by
  simp [test,«rav-pappa»,«rav-ashi»] at * <;> grind

theorem boundary (s : Prop) :
    ¬(test «rav-pappa» True s ∧ test «rav-ashi» False s) ∧ (test «rav-pappa» True s ∨ test «rav-ashi» False s) := by
  simp [test,«rav-pappa»,«rav-ashi»] at * <;> grind

end Talmud.ConsolationAndSpeech
