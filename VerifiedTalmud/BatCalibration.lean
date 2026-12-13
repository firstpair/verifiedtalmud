import VerifiedTalmud.Catalog

namespace Talmud.BatCalibration
open Catalog

/- SOURCE: Menachot 77a:3–5.
MODELING: Use Hisda’s equality and the quoted tenfold relations. Calibration at thirty seah per kor is an independent assumption explicitly supplied by the explanation. -/

def equal (p : Person) (bat : Nat) (ephah : Nat) := p=«rav-chisda» ∧ ephah=bat

def tenths (bat : Nat) (ephah : Nat) (homer : Nat) := 10*bat=homer ∧ 10*ephah=homer

def link (bat : Nat) (kor : Nat) := 10*bat=kor

theorem whyAScaleIsNeeded (bat : Nat) (ephah : Nat) (homer : Nat) : tenths bat ephah homer → equal «rav-chisda» bat ephah ∧ tenths 3 3 30 ∧ tenths 4 4 40 := by
  unfold equal tenths at *
  grind

theorem calibratedResult (bat : Nat) (ephah : Nat) (homer : Nat) (kor : Nat) : equal «rav-chisda» bat ephah → tenths bat ephah homer → link bat kor → kor=30 → ephah=3 ∧ bat=3 ∧ homer=30 := by
  unfold equal tenths link at *
  grind

end Talmud.BatCalibration
