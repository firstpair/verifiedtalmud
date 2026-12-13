import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 9:5:16. Yose bar Simeon bar Abba transmits the impossibility of saying enough. Rav’s separate exposition depicts weariness from repeating that word.
MODEL: Distinguish uttering the word from judging the blessing sufficient. Compare a literal reading of the former report with a judgment reading.
-/
namespace Talmud.DeclaringEnough
open Catalog

def test (v : Person) (literal spoken satisfied tired : Prop) := v=«rebbi-yose-b-simeon-b-abba» ∧ ((literal ∧ ¬spoken) ∨ (¬literal ∧ ¬satisfied)) ∨ v=«rav» ∧ tired ∧ spoken

theorem criterion (l s a t : Prop) :
    test «rebbi-yose-b-simeon-b-abba» l s a t ∧ test «rav» l s a t ↔ ¬l ∧ s ∧ ¬a ∧ t := by
  simp [test,«rebbi-yose-b-simeon-b-abba»,«rav»] at * <;> grind

theorem boundary (s a : Prop) (h : test «rav» False s a True) :
    (∃ l : Prop, test «rebbi-yose-b-simeon-b-abba» l s a True) ↔ ¬a := by
  constructor
  · rintro ⟨l,k⟩
    simp [test,«rebbi-yose-b-simeon-b-abba»,«rav»] at * <;> grind
  · intro k
    exact ⟨False,by simp [test,«rebbi-yose-b-simeon-b-abba»,«rav»,k]⟩

end Talmud.DeclaringEnough
