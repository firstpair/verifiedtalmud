import VerifiedTalmud.Catalog

namespace Talmud.TwoOccurrences
open Catalog

/- SOURCE: Megillah 8b:1–5.
MODELING: Represent Pappa’s two occurrences by their positive and negative functions in the example of two emissions. Compare a uniform lexical rule with Abaye’s context-dependent proposal. -/

def fits (p : Person) (reading : Bool → Prop) := p=«rav-pappa» ∧ reading true ∧ ¬reading false

theorem impossible (b : Prop) : ¬fits «rav-pappa» (fun _ => b) := by
  unfold fits at *
  grind

theorem unique (a b : Bool → Prop) (h : fits «rav-pappa» a) (k : fits «rav-pappa» b) : a=b := by
  funext x
  apply propext
  unfold fits at *
  cases x <;> grind

end Talmud.TwoOccurrences
