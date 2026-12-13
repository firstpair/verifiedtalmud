import VerifiedTalmud.Catalog
import VerifiedTalmud.Damages
/-! 53b:13–14. Compare Judah’s reading against the Mishnah by fixing the vessels-in-pit component of the existing opinion record. Other components can vary freely. -/
namespace Talmud.VesselAttribution
open Catalog

open BavaKamma
def reads (speaker : Option Person) (o : Opinions) :=
  (speaker = none ∧ o.vesselsInPit = .sages) ∨
  (speaker = some «rabbi-yehudah-b-ilai» ∧ o.vesselsInPit = .yehuda)

theorem distinguish (o p : Opinions) (h : reads (some «rabbi-yehudah-b-ilai») o) (k : reads none p) (d : Nat) (a : Harm) :
    liability o ⟨.bor d,.publicDomain,.vessels,a⟩ ≠ liability p ⟨.bor d,.publicDomain,.vessels,a⟩ := by
  simp [reads] at h k
  rw [pit_vessels_yehuda o d a h]
  simp [liability,pitLiability,k]

theorem animalAlone (o p : Opinions) (_h : reads (some «rabbi-yehudah-b-ilai») o) (_k : reads none p) (d : Nat) (hd : 10 ≤ d) :
    liability o ⟨.bor d,.publicDomain,.animal,.death⟩ =
    liability p ⟨.bor d,.publicDomain,.animal,.death⟩ := by
  rw [pit_ten_death_liable o d hd,pit_ten_death_liable p d hd]

theorem recovers (o : Opinions) (d : Nat) (a : Harm) :
    liability o ⟨.bor d,.publicDomain,.vessels,a⟩ = .full ↔ reads (some «rabbi-yehudah-b-ilai») o := by
  cases h : o.vesselsInPit <;> simp [liability,pitLiability,reads,h]

end Talmud.VesselAttribution
