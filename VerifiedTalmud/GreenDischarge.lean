import VerifiedTalmud.Catalog
/-! Niddah 19a:2–3. Keep the status of a stain distinct from the proposed liquid classification. Do not fill in Akavya’s view on the second question. -/
namespace Talmud.GreenDischarge
open Catalog

def ruling (teacher : Person) (stain liquid : Prop) :=
  (teacher = «akavyah-b-mahalalel» ∧ stain) ∨ (teacher = «rabbi-meir» ∧ (¬stain → liquid)) ∨
  (teacher = «rabbi-yose-b-chalafta» ∧ ¬stain ∧ ¬liquid)
theorem disagreement (s l : Prop) (h : ¬ s) :
    (ruling «rabbi-meir» s l ↔ l) ∧ (ruling «rabbi-yose-b-chalafta» s l ↔ ¬ l) := by
  simp [ruling,h,show «rabbi-meir» ≠ «rabbi-yose-b-chalafta» by decide,show «rabbi-yose-b-chalafta» ≠ «rabbi-meir» by decide]
theorem bothRejected (t : Person) : ruling t False False ↔ t = «rabbi-yose-b-chalafta» := by simp [ruling]
theorem firstQuestion (l : Prop) : ruling «akavyah-b-mahalalel» True l ∧ ¬ ruling «rabbi-yose-b-chalafta» True l := by
  simp [ruling,show «rabbi-yose-b-chalafta» ≠ «akavyah-b-mahalalel» by decide,show «rabbi-yose-b-chalafta» ≠ «rabbi-meir» by decide]

end Talmud.GreenDischarge
