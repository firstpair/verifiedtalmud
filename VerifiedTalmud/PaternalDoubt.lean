import VerifiedTalmud.Catalog

namespace Talmud.PaternalDoubt
open Catalog

/- SOURCE: Chullin 79a:12.
MODELING: Use the two proposed explanations of Rabbi Yehuda only. Ignoring paternal species with certainty would permit the maternal comparison. Uncertainty is inferred by eliminating that answer within this restricted pair. -/

def options (p : Person) (ignores : Prop) (uncertain : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (ignores ∨ uncertain)

def implication (ignores : Prop) (forbidden : Prop) := ignores → ¬forbidden

def consensus (p : Person) (forbidden : Prop) := p=«rav-huna-b-r-yehoshua» ∧ forbidden

theorem inferenceToDoubt (ignores : Prop) (uncertain : Prop) (forbidden : Prop) : options «rabbi-yehudah-b-ilai» ignores uncertain → implication ignores forbidden → consensus «rav-huna-b-r-yehoshua» forbidden → uncertain ∧ ¬ignores := by
  unfold options implication consensus at *
  grind

theorem needForTheDichotomy  : implication False True ∧ consensus «rav-huna-b-r-yehoshua» True ∧ ¬options «rabbi-yehudah-b-ilai» False False := by
  unfold options implication consensus at *
  grind

end Talmud.PaternalDoubt
