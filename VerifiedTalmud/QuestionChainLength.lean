import VerifiedTalmud.Catalog

namespace Talmud.QuestionChainLength
open Catalog

/- SOURCE: Jerusalem Talmud Kilayim 9:3:12.
MODELING: Model the reported chain beginning with Berekhiah, counting links rather than answers. Treat the alternative continuation to Yehoshua ben Levi as one more edge among distinct people. -/

def report (p : Person) (links : Nat) (persons : Nat) (selectedLinks : Nat) (extra : Prop) := p=«rabbi-berekhyah» ∧ links=4 ∧ persons=links+1 ∧ ((extra ∧ selectedLinks=links+1) ∨ (¬extra ∧ selectedLinks=links))

theorem ambiguousFive (links : Nat) (persons : Nat) (selectedLinks : Nat) (extra : Prop) : report «rabbi-berekhyah» links persons selectedLinks extra → persons=5 ∧ (selectedLinks=persons ↔ extra) := by
  unfold report at *
  grind

theorem upperBoundOnParticipants (links : Nat) (persons : Nat) (selectedLinks : Nat) (extra : Prop) : report «rabbi-berekhyah» links persons selectedLinks extra → 5≤selectedLinks+1 ∧ selectedLinks+1≤6 ∧ (selectedLinks+1=6 ↔ extra) := by
  unfold report at *
  grind

end Talmud.QuestionChainLength
