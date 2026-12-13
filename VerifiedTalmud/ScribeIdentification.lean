import VerifiedTalmud.Catalog
/-! 10:4:2. DISPUTE Abba and Ila on identification. MODELING writ = true for the husband’s bill, false for the wife’s receipt. -/
namespace Talmud.ScribeIdentification
open Catalog

def knows (teacher : Person) (writ husband wife : Prop) :=
  (teacher = «rabbi-abba» → husband ∧ wife) ∧ (writ → husband) ∧ (¬ writ → wife)

theorem bothDocuments (h w : Prop) :
    knows «rabbi-ila-jerusalem» True h w ∧ knows «rabbi-ila-jerusalem» False h w ↔ knows «rabbi-abba» True h w := by
  have n : «rabbi-ila-jerusalem» ≠ «rabbi-abba» := by decide
  simp [knows,n]
  grind

theorem contrast (d h w : Prop) : knows «rabbi-ila-jerusalem» d h w ∧ ¬ knows «rabbi-abba» d h w ↔
    (d ∧ h ∧ ¬ w) ∨ (¬ d ∧ w ∧ ¬ h) := by
  have n : «rabbi-ila-jerusalem» ≠ «rabbi-abba» := by decide
  unfold knows
  grind

theorem symmetric (p : Person) (d h w : Prop) :
    knows p d h w ↔ knows p (¬ d) w h := by
  unfold knows
  grind

end Talmud.ScribeIdentification
