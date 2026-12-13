import VerifiedTalmud.Catalog

namespace Talmud.CurbObstruction
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 11:2:4.
MODELING: Restrict Yudan’s qualification of Hiyya son of Rav to the smaller obstruction case. Middle contrasts with the road margin. -/

def broad (p : Person) (height : Nat) (width : Nat) (blocks : Prop) := p=«rav-hiyya-b-rav» ∧ height<10 ∧ width<4 ∧ blocks

def qualified (p : Person) (height : Nat) (width : Nat) (blocks : Prop) (middle : Prop) := p=«rabbi-yudan» ∧ height<10 ∧ width<4 ∧ blocks ∧ middle

theorem edgeException (height : Nat) (width : Nat) (blocks : Prop) (middle : Prop) : broad «rav-hiyya-b-rav» height width blocks ∧ ¬qualified «rabbi-yudan» height width blocks middle ↔ height<10 ∧ width<4 ∧ blocks ∧ ¬middle := by
  unfold broad qualified at *
  grind

theorem dimensionalExit (height : Nat) (width : Nat) (blocks : Prop) (middle : Prop) : middle → blocks → (¬qualified «rabbi-yudan» height width blocks middle ↔ height≥10 ∨ width≥4) := by
  unfold qualified at *
  grind

end Talmud.CurbObstruction
