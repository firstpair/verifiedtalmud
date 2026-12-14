import VerifiedTalmud.Catalog

namespace Talmud.PairedTexts
open Catalog

/- SOURCE: Sanhedrin 72b:9–10.
MODELING: Formalize only the hermeneutic obstruction. Two parallel explicit sources block extension by this route. The converse is not assumed. -/

def block (cited : Prop) (second : Prop) (extended : Prop) := cited ∧ second → ¬extended

def invocation (cited : Prop) (extended : Prop) := extended → cited

theorem missingParallel (cited : Prop) (second : Prop) (extended : Prop) : block cited second extended → invocation cited extended → extended → ¬second := by
  unfold block invocation at *
  grind

theorem noConverse (cited : Prop) (second : Prop) : cited → ¬second → ∀ b : Prop, block cited second b ∧ invocation cited b := by
  unfold block invocation at *
  grind

end Talmud.PairedTexts
