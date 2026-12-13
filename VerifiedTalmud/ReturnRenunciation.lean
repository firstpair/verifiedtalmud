import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 68b:1-5. Rav allows reverse renunciation while Samuel bars the return even apart from the cross-courtyard issue.
MODEL: Model only a valid first transfer and an optional effective return among the same parties. Track the resulting holder, without generalizing to different courtyards.
-/
namespace Talmud.ReturnRenunciation
open Catalog

def test (v : Person) (f r h : Prop) := f ∧ (v=«rav» ∨ v=«shmuel-(amora)» ∧ ¬r) ∧ (h ↔ r)

theorem criterion (f r h : Prop) :
    test «rav» f r h ∧ ¬test «shmuel-(amora)» f r h ↔ f ∧ r ∧ h := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

theorem boundary (r h : Prop) (q : test «rav» True r h) :
    test «shmuel-(amora)» True (¬r) (¬h) ↔ h := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

end Talmud.ReturnRenunciation
