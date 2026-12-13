import VerifiedTalmud.Catalog

namespace Talmud.ArkCorrection
open Catalog

/- SOURCE: Sotah 35a:21–22.
MODELING: Rava’s account of David’s error. Treat the two modes of transport as alternatives. Compare the reported mode with the required one, without extending to other transport. -/

def report (p : Person) (shoulder : Prop) (wagon : Prop) := p=«king-david» ∧ wagon ∧ (wagon → ¬shoulder)

def prediction (p : Person) (song : Prop) (stumble : Prop) := p=rava ∧ (song → stumble)

def failure (stumble : Prop) (shoulder : Prop) := (stumble ↔ ¬shoulder)

theorem reportedError (stumble : Prop) (shoulder : Prop) (wagon : Prop) : report «king-david» shoulder wagon → failure stumble shoulder → stumble := by
  unfold report failure at *
  grind

theorem noInverseEvidence (stumble : Prop) (shoulder : Prop) (wagon : Prop) : report «king-david» shoulder wagon → failure stumble shoulder → prediction rava True stumble ∧ prediction rava False stumble := by
  unfold report prediction failure at *
  grind

end Talmud.ArkCorrection
