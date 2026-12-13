import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 94a:16-18. The dilemma about Rabbi Yishmael contrasts a general denial of acquisition by alteration with an exception for gifts to the poor.
MODEL: Predict persistence of an obligation after alteration under each proposed explanation. Neither is declared the final view.
-/
namespace Talmud.PeahExplanations
open Catalog

def test (v : Person) (general poor : Prop) := v=«rabbi-yishmael-b-elisha» ∧ (general ∨ poor)

theorem criterion (p : Prop) :
    (test «rabbi-yishmael-b-elisha» True p ↔ test «rabbi-yishmael-b-elisha» False p) ↔ p := by
  simp [test] at * <;> grind

theorem boundary (g h : Prop) :
    ((∀ p : Prop, test «rabbi-yishmael-b-elisha» g p ↔ test «rabbi-yishmael-b-elisha» h p) ↔ (g ↔ h)) := by
  constructor
  · intro k
    simpa [test] using k False
  · intro k p
    simp [test,k]

end Talmud.PeahExplanations
