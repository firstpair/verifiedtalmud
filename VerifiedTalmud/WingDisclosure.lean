import VerifiedTalmud.Catalog

namespace Talmud.WingDisclosure
open Catalog

/- SOURCE: Chagigah 13b:9–10.
MODELING: Rav identifies the lost pair as the singing wings. Assume one loss, and distinguish permanent loss of covering from temporary exposure. -/

def report (p : Person) (songLoss : Prop) (footLoss : Prop) := p=rav ∧ songLoss ∧ ¬footLoss

def explanation (footLoss : Prop) (seen : Prop) (uncovered : Prop) := seen → footLoss ∨ uncovered

theorem temporaryExposure (songLoss : Prop) (footLoss : Prop) (seen : Prop) (uncovered : Prop) : report rav songLoss footLoss → explanation footLoss seen uncovered → seen → uncovered := by
  unfold report explanation at *
  grind

theorem countermodel  : report rav True False ∧ explanation False True True ∧ ¬explanation False True False := by
  unfold report explanation at *
  grind

end Talmud.WingDisclosure
