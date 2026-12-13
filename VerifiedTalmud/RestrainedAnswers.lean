import VerifiedTalmud.Catalog

namespace Talmud.RestrainedAnswers
open Catalog

/- SOURCE: Jerusalem Talmud Yoma 6:3:4.
MODELING: Use the explanation of Eliezer's indirect answers. Distinguish a substantive answer from a reportable tradition and allow a separate response by the Sages. -/

def discipline (p : Person) (heard : Prop) (ruled : Prop) := p=Person.eliezer ∧ (ruled → heard)

theorem unheardRuling (heard : Prop) (ruled : Prop) (alternative : Prop) : discipline Person.eliezer heard ruled → ¬heard → alternative → ¬ruled ∧ alternative := by
  unfold discipline at *
  grind

theorem noConverseInference  : discipline Person.eliezer True False ∧ discipline Person.eliezer False False := by
  unfold discipline at *
  grind

end Talmud.RestrainedAnswers
