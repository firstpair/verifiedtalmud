import VerifiedTalmud.Catalog

namespace Talmud.RoyalWidow
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 2:3:1.
MODELING: Compare only the royal-widow bar with Judah’s exception for a king. Removing a bar does not decide all marriage conditions. -/

def bar (royalWidow : Prop) := royalWidow

def qualified (p : Person) (kingSuitor : Prop) (royalWidow : Prop) := p=«rabbi-yehudah-b-ilai» ∧ royalWidow ∧ ¬kingSuitor

theorem royalException (kingSuitor : Prop) (royalWidow : Prop) : bar royalWidow ∧ ¬qualified «rabbi-yehudah-b-ilai» kingSuitor royalWidow ↔ kingSuitor ∧ royalWidow := by
  unfold bar qualified at *
  grind

theorem noReverse (kingSuitor : Prop) (royalWidow : Prop) : qualified «rabbi-yehudah-b-ilai» kingSuitor royalWidow → bar royalWidow := by
  unfold bar qualified at *
  grind

end Talmud.RoyalWidow
