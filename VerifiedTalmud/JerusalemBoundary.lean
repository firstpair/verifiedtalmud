import VerifiedTalmud.Catalog

namespace Talmud.JerusalemBoundary
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 6:1:16.
MODELING: Distinguish a proposed courtyard boundary from the Jerusalem boundary of the stated carrying exclusion. An origin outside Jerusalem lies outside the Temple court. -/

def strict (outsideCourt : Prop) := outsideCourt

def limited (outsideCity : Prop) := outsideCity

theorem intermediateZone (outsideCity : Prop) (outsideCourt : Prop) : (outsideCity → outsideCourt) → (¬(strict outsideCourt ↔ limited outsideCity) ↔ outsideCourt ∧ ¬outsideCity) := by
  unfold strict limited at *
  grind

theorem commonPermission (outsideCity : Prop) (outsideCourt : Prop) : (outsideCity → outsideCourt) → (¬strict outsideCourt ∧ ¬limited outsideCity ↔ ¬outsideCourt) := by
  unfold strict limited at *
  grind

end Talmud.JerusalemBoundary
