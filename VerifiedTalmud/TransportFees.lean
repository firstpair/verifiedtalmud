import VerifiedTalmud.Catalog

namespace Talmud.TransportFees
open Catalog

/- SOURCE: Bekhorot 29a:9–10.
MODELING: Abaye distinguishes pay for bringing and filling from pay for the rites themselves. Count unbundled charge components in common units. -/

def ancillary (p : Person) (bring : Nat) (fill : Nat) (rite : Nat) := p=abaye ∧ (0<bring+fill ∧ rite=0)

theorem criterion (bring : Nat) (fill : Nat) (rite : Nat) (h : 0<bring+fill+rite) : ¬ancillary abaye bring fill rite ↔ rite>0 := by
  unfold ancillary at *
  grind

theorem consequence (bring : Nat) (fill : Nat) (rite : Nat) (n : Nat) : ancillary abaye (bring+n) fill rite ↔ ancillary abaye bring (fill+n) rite := by
  unfold ancillary at *
  grind

end Talmud.TransportFees
