import VerifiedTalmud.Catalog

namespace Talmud.TyreInquiry
open Catalog

/- SOURCE: Jerusalem Talmud Avodah Zarah 1:4:4.
MODELING: Simeon ben Johanan requests verification. Model eight consecutive days in the reported royal inscription as a half-open interval. No inference that this duration alone decides purchasing rules. -/

def during (asker signer : Person) (start d : Nat) :=
  asker = «rebbi-simeon-b-johanan» ∧ signer = «king-diocletian» ∧ start ≤ d ∧ d < start+8

theorem possibleStarts (d s : Nat) :
    during «rebbi-simeon-b-johanan» «king-diocletian» s d ↔ d-7 ≤ s ∧ s ≤ d := by
  simp [during]
  omega

theorem pin (d s : Nat) :
    (during «rebbi-simeon-b-johanan» «king-diocletian» s d ∧
     during «rebbi-simeon-b-johanan» «king-diocletian» s (d+7)) ↔ s=d := by
  simp [during]
  omega

end Talmud.TyreInquiry
