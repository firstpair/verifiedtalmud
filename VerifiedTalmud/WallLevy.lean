import VerifiedTalmud.Catalog

namespace Talmud.WallLevy
open Catalog

/- SOURCE: Bava Batra 7b:12–13.
MODELING: Elazar asks Yohanan in two reports. Model a comparison between two households. A smaller distance means closer. Do not combine versions or infer an actual rate. -/

def first (asker respondent : Person) (distance : Prop) (a b x y : Nat) := asker=«rabbi-elazar-b-pedat» ∧ respondent=«rabbi-yochanan-b-napacha» ∧ ((distance ∧ x<y) ∨ (¬distance ∧ b<a))

theorem gap (a b x y : Nat) : first «rabbi-elazar-b-pedat» «rabbi-yochanan-b-napacha» False a b x y ∧ ¬first «rabbi-elazar-b-pedat» «rabbi-yochanan-b-napacha» True a b x y ↔ b<a ∧ y≤x := by
  unfold first at *
  grind

theorem reverse (a b x y : Nat) : first «rabbi-elazar-b-pedat» «rabbi-yochanan-b-napacha» False a b x y ∧ first «rabbi-elazar-b-pedat» «rabbi-yochanan-b-napacha» True b a y x ↔ b<a ∧ y<x := by
  unfold first at *
  grind

end Talmud.WallLevy
