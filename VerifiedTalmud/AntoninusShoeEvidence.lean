import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Megillah 1:11:4. The discussion of Antoninus and Rabbi considers whether Yom Kippur footwear establishes conversion.
MODEL: Compare the two explanations explicitly allowed for the observed practice, conversion c or participation as a God-fearer g. Treat them only as sufficient explanatory options, not an exhaustive classification of people.
-/
namespace Talmud.AntoninusShoeEvidence
open Catalog

def test (v w : Person) (c g : Prop) := v=«antoninus1» ∧ w=«rabi» ∧ (c ∨ g)

theorem criterion (g : Prop) :
    test «antoninus1» «rabi» True g ∧ test «antoninus1» «rabi» False g ↔ g := by
  simp [test,«antoninus1»,«rabi»] at * <;> grind

theorem boundary (c g : Prop) (q : test «antoninus1» «rabi» c g) :
    ¬test «antoninus1» «rabi» False g ↔ c ∧ ¬g := by
  simp [test,«antoninus1»,«rabi»] at * <;> grind

end Talmud.AntoninusShoeEvidence
