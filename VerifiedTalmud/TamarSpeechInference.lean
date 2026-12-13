import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 21a:19. Rav uses Tamar’s statement about the king to exclude the ordinary marital descent alternative.
MODEL: Treat the statement as evidence of eligibility only on the argumentative assumption that its premise can be relied on. Restrict to the two possibilities contrasted by the speaker. No independent historical claim.
-/
namespace Talmud.TamarSpeechInference
open Catalog

def test (v w : Person) (r m e : Prop) := v=«rav» ∧ w=«tamar-(absalom)» ∧ ((r → e) ∧ (m → ¬e))

theorem criterion (r m : Prop) :
    (∃ e : Prop, test «rav» «tamar-(absalom)» r m e) ↔ ¬(r ∧ m) := by
  constructor
  · rintro ⟨e,h⟩
    simp [test] at h
    grind
  · intro h
    exact ⟨r, by simp [test] <;> grind⟩

theorem boundary (r m e : Prop) (q : test «rav» «tamar-(absalom)» r m e) :
    (test «rav» «tamar-(absalom)» r (¬m) e ↔ ¬e) ∧ (r → ¬m) := by
  simp [test,«rav»,«tamar-(absalom)»] at * <;> grind

end Talmud.TamarSpeechInference
