import VerifiedTalmud.Catalog

namespace Talmud.VowLinks
open Catalog

/- SOURCE: Nazir 21a:1–5.
MODELING: Compare a chain of two responses with attachment directly to the first declaration. Use a strict responding window and nonnegative successive delays. -/

def vowLinks (a : Nat) (b : Nat) (window : Nat) := a<window ∧ b<window

theorem criterion (a : Nat) (b : Nat) (window : Nat) : vowLinks a b window ∧ ¬a+b<window ↔ a<window ∧ window-a≤b ∧ b<window := by
  unfold vowLinks at *
  grind

theorem consequence (window : Nat) : vowLinks (window-1) (window-1) window ∧ window≤window-1+(window-1) ↔ 2≤window := by
  unfold vowLinks at *
  grind

end Talmud.VowLinks
