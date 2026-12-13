import VerifiedTalmud.Catalog

namespace Talmud.RespectUntilUnseen
open Catalog

/- SOURCE: Yoma 53a:24–25.
MODELING: Track Rabbi Elazar's response while still in sight in each of two separate departure scenarios. No constraints after visibility ends. -/

def conduct (p : Person) (start : Nat) (hidden : Nat) (now : Nat) (teacherLeaves : Prop) (stays : Prop) (backs : Prop) := p=«rabbi-elazar-b-pedat» ∧ (start≤now ∧ now<hidden → (teacherLeaves → stays) ∧ (¬teacherLeaves → backs))

theorem absentResponses (start : Nat) (hidden : Nat) (now : Nat) (teacherLeaves : Prop) (stays : Prop) (backs : Prop) : conduct «rabbi-elazar-b-pedat» start hidden now teacherLeaves stays backs → start≤now → ¬stays → ¬backs → hidden≤now := by
  unfold conduct at *
  grind

theorem identifyingTheMover (start : Nat) (hidden : Nat) (now : Nat) (teacherLeaves : Prop) (stays : Prop) (backs : Prop) : conduct «rabbi-elazar-b-pedat» start hidden now teacherLeaves stays backs → start≤now → now<hidden → ¬(stays ∧ backs) → (teacherLeaves ↔ stays) := by
  unfold conduct at *
  grind

end Talmud.RespectUntilUnseen
