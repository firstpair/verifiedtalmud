import VerifiedTalmud.Catalog

namespace Talmud.MarshWidth
open Catalog

/- SOURCE: Shabbat 100b:4.
MODELING: Abaye’s hypothetical width restriction compared with the Mishnah’s inclusion of both widths. Consider positive widths alone. -/

def proposed (p : Person) (width : Nat) := p=abaye ∧ width>0 ∧ width<4

def included (width : Nat) := width>0

theorem rejectedCases (width : Nat) : included width ∧ ¬proposed abaye width ↔ 4≤width := by
  unfold proposed included at *
  grind

theorem boundaryMovement (width : Nat) (extra : Nat) : proposed abaye width → (¬proposed abaye (width+extra) ↔ 4-width≤extra) := by
  unfold proposed at *
  grind

end Talmud.MarshWidth
