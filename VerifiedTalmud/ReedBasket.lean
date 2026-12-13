import VerifiedTalmud.Catalog

namespace Talmud.ReedBasket
open Catalog

/- SOURCE: Shabbat 8a:2–3.
MODELING: At height ten, isolate the diameter cutoff for Abaye and Rava’s additional reed-end rationale. Treat widths as positive handbreadths in the stated round-basket case. -/

def exempt (p : Person) (width : Nat) := 6≤width ∨ p=rava

theorem gap (w : Nat) : exempt rava w ∧ ¬exempt abaye w ↔ w<6 := by
  have h : abaye ≠ rava := by decide
  unfold exempt; grind

theorem cross (w k : Nat) (h : w<6) : (exempt abaye (w+k) ↔ exempt rava (w+k)) ↔ k≥6-w := by
  have ne : abaye ≠ rava := by decide
  unfold exempt; grind

end Talmud.ReedBasket
