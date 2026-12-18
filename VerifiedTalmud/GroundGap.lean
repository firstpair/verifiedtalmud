import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.GroundGap
open Catalog

/- SOURCE: Eruvin 16b:3.
MODELING: Assume the gap would ordinarily qualify. Model Rava's exception for the low gap traversable by kids, not a numerical threshold. -/

def rule (p : Person) (joins : Prop) (low : Prop) (passable : Prop) := p=rava ∧ (joins ↔ ¬(low ∧ passable))

def attribution3 : List String := ["רבא", "אמר", "מדסיפא", "רבן", "שמעון", "בן", "גמליאל", "רישא", "נמי", "רבן", "שמעון", "בן", "גמליאל", "וכי", "אמר", "רבן", "שמעון", "בן", "גמליאל", "אמרי'", "לבוד", "הנ\"מ", "למעלה", "אבל", "למטה", "הוה", "ליה", "כמחיצה", "שהגדיים", "בוקעין", "בה", "לא", "אמרי'", "לבוד"]

def participant (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((attribution3.drop 2).take 5 = ["מדסיפא", "רבן", "שמעון", "בן", "גמליאל"]) else
  false

theorem whatRefusalImplies (joins : Prop) (low : Prop) (passable : Prop) : (participant «rabban-shimon-b-gamliel-(ii)» = true) ∧
    (rule rava joins low passable → ¬joins → low ∧ passable) := by
  refine ⟨by decide, ?_⟩
  unfold rule at *
  grind

theorem heightSensitivity (joins : Prop) (low : Prop) (passable : Prop) : (participant «rabban-shimon-b-gamliel-(ii)» = true) ∧
    (rule rava joins low passable → ∀ b : Prop, rule rava b (¬low) passable → (¬(joins ↔ b) ↔ passable)) := by
  refine ⟨by decide, ?_⟩
  unfold rule at *
  grind

end Talmud.GroundGap
