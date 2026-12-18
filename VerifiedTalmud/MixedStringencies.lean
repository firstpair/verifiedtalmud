import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.MixedStringencies
open Catalog

/- SOURCE: Chullin 43b:12–14.
MODELING: Represent the two abstract objections as separate predicates. Rava combines a strict threshold with the restrictive location classification. Each original view lacks one condition. -/

def mixed (p : Person) (threshold : Prop) (location : Prop) := p=rava ∧ threshold ∧ location

def first (p : Person) (threshold : Prop) (location : Prop) := p=rav ∧ threshold ∧ ¬location

def second (p : Person) (threshold : Prop) (location : Prop) := p=«shmuel-(amora)» ∧ ¬threshold ∧ location

def attribution14 : List String := ["איגלגל", "מילתא", "מטאי", "לקמיה", "דר'", "אבא", "אמר", "להו", "תורא", "בין", "לרב", "בין", "לשמואל", "שרי", "זילו", "אמרו", "ליה", "לבריה", "דרב", "יוסף", "בר", "חמא", "דלשלים", "דמי", "תורא", "למריה"]

def participant (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((attribution14.drop 4).take 2 = ["דר'", "אבא"]) else
  if p = «rav-yosef-b-chama» then decide ((attribution14.drop 18).take 4 = ["דרב", "יוסף", "בר", "חמא"]) else
  false

theorem noSingleSupport (threshold : Prop) (location : Prop) : (participant «rabbi-abba» = true ∧
     participant «rav-yosef-b-chama» = true) ∧
    (mixed rava threshold location → ¬first rav threshold location ∧ ¬second «shmuel-(amora)» threshold location) := by
  refine ⟨by decide, ?_⟩
  unfold mixed first second at *
  grind

theorem preciselyThree (threshold : Prop) (location : Prop) : (participant «rabbi-abba» = true ∧
     participant «rav-yosef-b-chama» = true) ∧
    (threshold ∨ location → (mixed rava threshold location ↔ ¬first rav threshold location ∧ ¬second «shmuel-(amora)» threshold location)) := by
  refine ⟨by decide, ?_⟩
  unfold mixed first second at *
  grind

end Talmud.MixedStringencies
