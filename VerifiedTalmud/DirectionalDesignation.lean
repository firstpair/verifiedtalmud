import VerifiedTalmud.Catalog

namespace Talmud.DirectionalDesignation
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 3:3:3–4.
MODELING: Contrast Shimon's sufficiency of the reported formula and the Sages' demand for a definite portion as explained by Lakish. Treat north and south as alternative specifications. -/

def shimon (p : Person) (effective : Prop) := p=«shimon-bar-yochai» ∧ effective

def sages (p : Person) (north : Prop) (south : Prop) (effective : Prop) := p=«rabbi-shimon-b-lakish» ∧ (effective → north ∨ south)

theorem separatingFormula (north : Prop) (south : Prop) (effective : Prop) : shimon «shimon-bar-yochai» effective ∧ ¬sages «rabbi-shimon-b-lakish» north south effective ↔ effective ∧ ¬north ∧ ¬south := by
  unfold shimon sages at *
  grind

theorem noImpliedSufficiency (north : Prop) (south : Prop) : north ∨ south → sages «rabbi-shimon-b-lakish» north south True ∧ sages «rabbi-shimon-b-lakish» north south False ∧ ¬shimon «shimon-bar-yochai» False := by
  unfold shimon sages at *
  grind

end Talmud.DirectionalDesignation
