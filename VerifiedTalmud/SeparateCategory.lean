import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SeparateCategory
open Catalog

/- SOURCE: Sanhedrin 64a:18.
MODELING: Compare the two proposed scopes for the special category, leaving all act requirements fixed. -/

def first (specific : Prop) (other : Prop) := specific ∨ other

def second (p : Person) (specific : Prop) := p=«rabbi-elazar-b-shimon» ∧ specific

def attribution18 : List String := ["גמ׳", "קתני", "ע\"ז", "וקתני", "מולך", "אמר", "רבי", "אבין", "תנן", "כמאן", "דאמר", "מולך", "לאו", "ע\"ז", "היא", "דתניא", "אחד", "למולך", "ואחד", "לשאר", "ע\"ז", "חייב", "רבי", "אלעזר", "ברבי", "שמעון", "אומר", "למולך", "חייב", "שלא", "למולך", "פטור"]

def participant (p : Person) : Bool :=
  if p = «rabbi-avin-(ravin)» then decide ((attribution18.drop 6).take 2 = ["רבי", "אבין"]) else
  false

theorem disputeWitness (specific : Prop) (other : Prop) : (participant «rabbi-avin-(ravin)» = true) ∧
    (first specific other ∧ ¬second «rabbi-elazar-b-shimon» specific ↔ other ∧ ¬specific) := by
  refine ⟨by decide, ?_⟩
  unfold first second at *
  grind

theorem exhaustiveDivision (specific : Prop) (other : Prop) : (participant «rabbi-avin-(ravin)» = true) ∧
    (specific ∨ other → ((first specific other ↔ second «rabbi-elazar-b-shimon» specific) ↔ specific)) := by
  refine ⟨by decide, ?_⟩
  unfold first second at *
  grind

end Talmud.SeparateCategory
