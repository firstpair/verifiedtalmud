import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 41a:10-11. Abaye recalls the Sages’ completion rule. The Gemara narrows one reading to Hanukkah and Purim.
MODEL: Test the recalled rule under its broad and narrow readings for cases already in the discussion. Do not infer Abaye’s own final decision.
-/
namespace Talmud.FestivalCompletionScope
open Catalog

def test (v : Person) (broad hanukkah purim : Prop) := v=«abaye» ∧ (broad ∨ hanukkah ∨ purim)

theorem criterion (h p : Prop) :
    test «abaye» True h p ∧ ¬test «abaye» False h p ↔ ¬h ∧ ¬p := by
  simp [test] at * <;> grind

theorem boundary (h p : Prop) :
    (∀ b : Prop, test «abaye» b h p) ↔ h ∨ p := by
  constructor
  · intro k
    simpa [test] using k False
  · intro k b
    simp [test] at * <;> grind

end Talmud.FestivalCompletionScope
