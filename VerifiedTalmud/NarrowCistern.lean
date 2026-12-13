import VerifiedTalmud.Catalog

namespace Talmud.NarrowCistern
open Catalog

/- SOURCE: Eruvin 22a:14–16.
MODELING: Take the final distinction as a comparison at admissible area. Excess length means too long under the dimensional reading of Rabbi Shimon ben Elazar. Margin counts the extra area out to the boards in the rejected reading. Assume all other spacing requirements met. -/

def areaOnly (p : Person) (area : Nat) (cap : Nat) := p=«rabbi-yehudah-b-ilai» ∧ area≤cap

def shapeTest (p : Person) (area : Nat) (cap : Nat) (excessLength : Prop) := p=«rabbi-shimon-b-elazar» ∧ area≤cap ∧ ¬excessLength

def withBoards (area : Nat) (cap : Nat) (margin : Nat) := area+margin≤cap

theorem disjointExplanations (area : Nat) (cap : Nat) (margin : Nat) (excessLength : Prop) : shapeTest «rabbi-shimon-b-elazar» area cap excessLength ∧ ¬withBoards area cap margin ↔ areaOnly «rabbi-yehudah-b-ilai» area cap ∧ ¬excessLength ∧ cap-area<margin := by
  unfold areaOnly shapeTest withBoards at *
  grind

theorem distinctiveShape (area : Nat) (cap : Nat) (margin : Nat) (excessLength : Prop) : withBoards area cap margin → (areaOnly «rabbi-yehudah-b-ilai» area cap ∧ ¬shapeTest «rabbi-shimon-b-elazar» area cap excessLength ↔ excessLength) := by
  unfold areaOnly shapeTest withBoards at *
  grind

end Talmud.NarrowCistern
