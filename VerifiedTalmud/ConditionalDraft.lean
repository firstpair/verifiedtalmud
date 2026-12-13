import VerifiedTalmud.Catalog

namespace Talmud.ConditionalDraft
open Catalog

/- SOURCE: Gittin 85a:1–6.
MODELING: For a condition after the essential text, compare Rava’s dispute with Zeira’s agreement. Rabbi’s view is contrasted with the Rabbis. Do not infer agreement on a condition written earlier. -/

def covered (voice : Person) (late rabbi : Prop) := late ∧ (voice=«rav-zera» ∨ (voice=rava ∧ ¬rabbi))

theorem gap (l r : Prop) : covered «rav-zera» l r ∧ ¬covered rava l r ↔ l ∧ r := by
  have ne : rava ≠ «rav-zera» := by decide
  unfold covered; grind

theorem joint (l r : Prop) : covered «rav-zera» l r ∧ covered rava l r ↔ l ∧ ¬r := by
  have ne : rava ≠ «rav-zera» := by decide
  unfold covered; grind

end Talmud.ConditionalDraft
