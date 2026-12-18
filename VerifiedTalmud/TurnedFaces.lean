import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.TurnedFaces
open Catalog

/- SOURCE: Yoma 73a:13.
MODELING: Treat the two accounts as competing identifications of the sole speaker. Ami and Asi denote turning away. No inference about the correctness of the teaching is assumed. -/

def first (p : Person) (abbahu : Prop) (hiya : Prop) (ami : Prop) (asi : Prop) := p=«rabbi-abahu» ∧ abbahu ∧ ¬hiya ∧ ami ∧ asi

def other (p : Person) (abbahu : Prop) (hiya : Prop) (ami : Prop) (asi : Prop) := p=«rabbi-chiyya-b-abba» ∧ hiya ∧ ¬abbahu ∧ ami ∧ asi

def attribution13 : List String := ["יתיב", "רבי", "אבהו", "וקאמר", "לה", "להא", "שמעתא", "משמיה", "דרבי", "יוחנן", "אהדרינהו", "רבי", "אמי", "ורבי", "אסי", "לאפייהו", "איכא", "דאמרי", "רבי", "חייא", "בר", "אבא", "אמרה", "ואהדרינהו", "רבי", "אמי", "ורבי", "אסי", "לאפייהו"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution13.drop 8).take 2 = ["דרבי", "יוחנן"]) else
  if p = «rabbi-ammi» then decide ((attribution13.drop 10).take 3 = ["אהדרינהו", "רבי", "אמי"]) else
  if p = «rabbi-assi» then decide ((attribution13.drop 10).take 5 = ["אהדרינהו", "רבי", "אמי", "ורבי", "אסי"]) else
  false

theorem stableTestimony (abbahu : Prop) (hiya : Prop) (ami : Prop) (asi : Prop) : (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-ammi» = true ∧
     participant «rabbi-assi» = true) ∧
    (first «rabbi-abahu» abbahu hiya ami asi ∨ other «rabbi-chiyya-b-abba» abbahu hiya ami asi → ami ∧ asi ∧ (abbahu ↔ ¬hiya)) := by
  refine ⟨by decide, ?_⟩
  unfold first other at *
  grind

theorem jointAttribution (abbahu : Prop) (hiya : Prop) (ami : Prop) (asi : Prop) : (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-ammi» = true ∧
     participant «rabbi-assi» = true) ∧
    (abbahu ∧ hiya → ¬(first «rabbi-abahu» abbahu hiya ami asi ∨ other «rabbi-chiyya-b-abba» abbahu hiya ami asi)) := by
  refine ⟨by decide, ?_⟩
  unfold first other at *
  grind

end Talmud.TurnedFaces
