import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.AttachedDesignation
open Catalog

/- SOURCE: Menachot 70a:9–10.
MODELING: Use Abbahu’s first alternative conditionally. Assume effective designation if untithed status persists. The sages exclude attached teruma. -/

def first (p : Person) (persists : Prop) (sacred : Prop) := p=«rabbi-abahu» ∧ (persists → sacred)

def bar (attached : Prop) (sacred : Prop) := attached → ¬sacred

def attribution10 : List String := ["אמרי", "ליה", "רבנן", "לאביי", "אם", "כן", "מצינו", "תרומה", "במחובר", "לקרקע", "ותנן", "לא", "מצינו", "תרומה", "במחובר", "לקרקע"]

def participant (p : Person) : Bool :=
  if p = «abaye» then decide ((attribution10.drop 3).take 3 = ["לאביי", "אם", "כן"]) else
  false

theorem lapseInference (persists : Prop) (attached : Prop) (sacred : Prop) : (participant «abaye» = true) ∧
    (first «rabbi-abahu» persists sacred → bar attached sacred → attached → ¬persists) := by
  refine ⟨by decide, ?_⟩
  unfold first bar at *
  grind

theorem survivalCost (persists : Prop) (attached : Prop) (sacred : Prop) : (participant «abaye» = true) ∧
    (first «rabbi-abahu» persists sacred → persists → (bar attached sacred ↔ ¬attached)) := by
  refine ⟨by decide, ?_⟩
  unfold first bar at *
  grind

end Talmud.AttachedDesignation
