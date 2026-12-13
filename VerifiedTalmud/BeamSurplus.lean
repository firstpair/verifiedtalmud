import VerifiedTalmud.Catalog

namespace Talmud.BeamSurplus
open Catalog

/- SOURCE: Taanit 25a:7–8.
MODELING: One-dimensional accounting for the report of the beams projecting a cubit on each side. Distinguish what Peleimu says he saw from what he says he was told. No determination of the cause or intervention. -/

def observed (p : Person) (unit span length : Nat) :=
  p = «peleimu» ∧ length = unit + span + unit

def reported (p subject : Person) (sameHouse : Prop) :=
  p = «peleimu» ∧ subject = «rabbi-chanina-b-dosa» ∧ sameHouse

theorem difference (u s endLength original : Nat) (short : original < s)
    (h : observed «peleimu» u s endLength) :
    endLength-original = (s-original) + 2*u ∧ 2*u < endLength-original := by
  unfold observed at h
  omega

theorem fixedProjection (u w a b x y : Nat) (h : observed «peleimu» u a x)
    (k : observed «peleimu» w b y) (units : u=w) : x ≤ y ↔ a ≤ b := by
  unfold observed at *
  omega

theorem attribution (u s l : Nat) (h : observed «peleimu» u s l) :
    ∃ claim, observed «peleimu» u s l ∧ ¬ reported «peleimu» «rabbi-chanina-b-dosa» claim := by
  exact ⟨False,h,fun p => p.2.2⟩

end Talmud.BeamSurplus
