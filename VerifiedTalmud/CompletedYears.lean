import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 48a:3-5. Rav cites valuations and Rav Yosef the chapter’s age rules. Rav Yosef denies disagreement, supported by Rav’s own chapter ruling.
MODEL: Use one flag for each application of the full-year principle. Include Rav’s independent statement and only Rav Yosef’s explicit positive application.
-/
namespace Talmud.CompletedYears
open Catalog

def test (v : Person) (valuations chapter : Prop) := chapter ∧ (v=«rav-yosef-b-chiyya» ∨ valuations)

theorem containment (a b : Prop) (h : test «rav» a b) :
    test «rav-yosef-b-chiyya» a b ∧ a := by
  simp [test,«rav»,«rav-yosef-b-chiyya»] at * <;> grind

theorem asymmetry (a b : Prop) :
    (test «rav-yosef-b-chiyya» a b ∧ ¬test «rav» a b) ↔ b ∧ ¬a := by
  simp [test,«rav»,«rav-yosef-b-chiyya»] at * <;> grind

end Talmud.CompletedYears
