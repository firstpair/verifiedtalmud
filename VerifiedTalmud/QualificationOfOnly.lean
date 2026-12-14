import VerifiedTalmud.Catalog

namespace Talmud.QualificationOfOnly
open Catalog

/- SOURCE: Berakhot 40a:3.
MODELING: Test the logical scope of Hiyya’s restrictive expression against the two alternatives mentioned. The predicates describe textual categories only, without physiological claims. -/

def base (p : Person) (seated : Prop) := p=«rabbi-chiyya» ∧ seated

def qualified (seated : Prop) (soil : Prop) (slope : Prop) := seated ∨ soil ∨ (¬soil ∧ slope)

theorem additionalCases (seated : Prop) (soil : Prop) (slope : Prop) : qualified seated soil slope ∧ ¬base «rabbi-chiyya» seated ↔ ¬seated ∧ (soil ∨ slope) := by
  unfold base qualified at *
  grind

theorem fallbackEffect (seated : Prop) (soil : Prop) (slope : Prop) : ¬(qualified seated soil slope ↔ qualified seated soil (¬slope)) ↔ ¬seated ∧ ¬soil := by
  unfold qualified at *
  grind

end Talmud.QualificationOfOnly
