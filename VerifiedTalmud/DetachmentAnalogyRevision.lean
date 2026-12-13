import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Challah 4:2:7. The revised explanation compares Rabbi Akiva’s analogy to a deferred designation followed by actual detachment.
MODEL: Examine only the factual distinction in the two revised examples. At observation t a declaration at d has occurred. In Rabbi Akiva’s example detachment at h must have followed by then. The shorter formula by itself does not assert completion.
-/
namespace Talmud.DetachmentAnalogyRevision
open Catalog

def test (v : Person) (f : Prop) (d h t : Nat) := v=«rabbi-akiva» ∧ (d≤t ∧ (f → d≤h ∧ h≤t))

theorem criterion (d h t : Nat) (q : d≤h) :
    test «rabbi-akiva» False d h t ∧ ¬test «rabbi-akiva» True d h t ↔ d≤t ∧ t<h := by
  simp [test] at * <;> grind

theorem boundary (d h t k : Nat) (q : test «rabbi-akiva» False d h t) (p : t<h) :
    test «rabbi-akiva» True d h (t+k) ↔ h-t≤k := by
  simp [test] at * <;> grind

end Talmud.DetachmentAnalogyRevision
