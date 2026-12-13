import VerifiedTalmud.Catalog

namespace Talmud.LaterGifts
open Catalog

/- SOURCE: Ketubot 73b:9–10.
MODELING: Abaye cites defective first betrothals. Compare subsequent gifts tied to that first act with the first view's possible independent later basis. -/

def laterGifts (p : Person) (gifts : Prop) (tied : Prop) (fresh : Prop) (valid : Prop) := p=abaye ∧ ((gifts → tied) ∧ (valid ↔ fresh ∨ (gifts ∧ ¬tied)))

theorem criterion (gifts : Prop) (tied : Prop) (fresh : Prop) (valid : Prop) (h : laterGifts abaye gifts tied fresh valid) : valid ↔ fresh := by
  unfold laterGifts at *
  grind

theorem consequence : ¬laterGifts abaye True False True True := by
  unfold laterGifts at *
  grind

end Talmud.LaterGifts
