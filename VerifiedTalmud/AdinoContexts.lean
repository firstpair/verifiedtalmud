import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.AdinoContexts
open Catalog

/- SOURCE: Moed Katan 16b:26.
MODELING: Read Adino here as an epithet of David. Treat softness and hardness as opposite idealized responses to the two contexts. -/

def portrait (p : Person) (studying : Prop) (departing : Prop) (gentle : Prop) := p=«king-david» ∧ (studying → gentle) ∧ (departing → ¬gentle)

def attribution26 : List String := ["ראש", "השלישים", "תהא", "ראש", "לשלשת", "אבות", "הוא", "עדינו", "העצני", "כשהיה", "יושב", "ועוסק", "בתורה", "היה", "מעדן", "עצמו", "כתולעת", "ובשעה", "שיוצא", "למלחמה", "היה", "מקשה", "עצמו", "כעץ"]

def participant (p : Person) : Bool :=
  if p = «adino» then decide ((attribution26.drop 7).take 2 = ["עדינו", "העצני"]) else
  false

theorem contextSeparation (studying : Prop) (departing : Prop) (gentle : Prop) : (participant «adino» = true) ∧
    (portrait «king-david» studying departing gentle → ¬(studying ∧ departing)) := by
  refine ⟨by decide, ?_⟩
  unfold portrait at *
  grind

theorem recoverContext (studying : Prop) (departing : Prop) (gentle : Prop) : (participant «adino» = true) ∧
    (portrait «king-david» studying departing gentle → studying ∨ departing → (gentle ↔ studying)) := by
  refine ⟨by decide, ?_⟩
  unfold portrait at *
  grind

end Talmud.AdinoContexts
