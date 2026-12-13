import VerifiedTalmud.Catalog

namespace Talmud.WallFootprints
open Catalog

/- SOURCE: Bava Batra 2a:1–2.
MODELING: Encode the four successive masonry options by indices zero to three, each reducing both individual contributions by half a handbreadth. Width uses half-handbreadths. -/

def wallFootprints (choice : Nat) (eachSide : Nat) (width : Nat) := choice≤3 ∧ eachSide+choice=6 ∧ width=2*eachSide

theorem criterion (choice : Nat) (eachSide : Nat) (width : Nat) (h : wallFootprints choice eachSide width) : 6≤width ∧ width≤12 := by
  unfold wallFootprints at *
  grind

theorem consequence (choice : Nat) (eachSide : Nat) (width : Nat) (h : wallFootprints choice eachSide width) : 2*choice=12-width := by
  unfold wallFootprints at *
  grind

end Talmud.WallFootprints
