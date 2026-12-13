import VerifiedTalmud.Catalog

namespace Talmud.ConditionalPebbleDilemma
open Catalog

/- SOURCE: Bava Kamma 19a:4–5.
MODELING: Rava's inquiry might be posed under a conditional assumption only. Compare an unconditional inference from asking about notice with that weaker reconstruction, without deciding either dilemma. -/

def inference (deviation : Prop) (noticeQuestion : Prop) := noticeQuestion → ¬deviation

def conditional (p : Person) (deviation : Prop) (noticeQuestion : Prop) := p=rava ∧ (¬deviation → noticeQuestion)

theorem nonreversibleStep (noticeQuestion : Prop) : noticeQuestion → conditional rava True noticeQuestion ∧ conditional rava False noticeQuestion := by
  unfold conditional at *
  grind

theorem additionalAssumption (deviation : Prop) (noticeQuestion : Prop) : conditional rava deviation noticeQuestion ∧ inference deviation noticeQuestion ↔ (noticeQuestion ↔ ¬deviation) := by
  unfold inference conditional at *
  grind

end Talmud.ConditionalPebbleDilemma
