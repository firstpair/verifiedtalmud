import VerifiedTalmud.Catalog

namespace Talmud.BreachedArea
open Catalog

/- SOURCE: Eruvin 25b:2–4.
MODELING: Zeira’s first explanation adds courtyard area to the fully breached enclosure. Use an arbitrary scale for the two-seah limit. The objection and alternative based on wall space are left separate. -/

def exceeds (p : Person) (plot : Nat) (yard : Nat) (limit : Nat) := p=«rav-zera» ∧ (limit<plot+yard)

theorem criterion (plot : Nat) (yard : Nat) (limit : Nat) (h : plot≤limit) : exceeds «rav-zera» plot yard limit ↔ limit-plot<yard := by
  unfold exceeds at *
  grind

theorem consequence (plot : Nat) (yard : Nat) (limit : Nat) (w : Nat) : exceeds «rav-zera» plot yard limit ∧ ¬exceeds «rav-zera» plot w limit ↔ plot+w≤limit ∧ limit<plot+yard := by
  unfold exceeds at *
  grind

end Talmud.BreachedArea
