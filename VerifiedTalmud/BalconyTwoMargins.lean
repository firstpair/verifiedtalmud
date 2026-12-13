import VerifiedTalmud.Catalog

namespace Talmud.BalconyTwoMargins
open Catalog

/- SOURCE: Eruvin 87a:5–6.
MODELING: Measure a handbreadth and each of two equal positive margins in arbitrary ticks. Compare ordinary upright and corner requirements. -/

def upright (unit : Nat) (margin : Nat) (width : Nat) (height : Nat) := 10*unit≤height ∧ 6*unit+2*margin≤width

def corner (p : Person) (unit : Nat) (margin : Nat) (width : Nat) (height : Nat) := p=«rav-huna-b-r-yehoshua» ∧ 10*unit≤height ∧ 2*unit+2*margin≤width

theorem widthSaved (unit : Nat) (margin : Nat) (width : Nat) (height : Nat) : corner «rav-huna-b-r-yehoshua» unit margin width height ↔ upright unit margin (width+4*unit) height := by
  unfold upright corner at *
  grind

theorem oneTickShort (unit : Nat) (margin : Nat) (width : Nat) (height : Nat) : 0<unit → width=2*unit+2*margin → ¬upright unit margin (width+4*unit-1) height := by
  unfold upright at *
  grind

end Talmud.BalconyTwoMargins
