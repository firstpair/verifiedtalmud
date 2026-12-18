import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.UnmentionedCompanion
open Catalog

/- SOURCE: Gittin 5b:3–6.
MODELING: Compare the initial expertise explanation of the ruling to Shimon bar Abba with the later reply using a second agent. Use absence of a declaration as the observed outcome. -/

def first (p : Person) (expert : Prop) (declare : Prop) := p=«rabbi-yehoshua-b-levi» ∧ (declare ↔ ¬expert)

def answer (p : Person) (second : Prop) (declare : Prop) := p=«rabbi-shimon-b-abba» ∧ second ∧ ¬declare

def attribution5 : List String := ["ותסברא", "והא", "רבה", "אית", "ליה", "דרבא", "ועוד", "הא", "אמרינן", "שמא", "יחזור", "דבר", "לקלקולו"]

def participant (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((attribution5.drop 2).take 1 = ["רבה"]) else
  if p = «rava» then decide ((attribution5.drop 5).take 1 = ["דרבא"]) else
  false

theorem compatibleReadings (expert : Prop) (second : Prop) (declare : Prop) : (participant «rabbah-b-nachmani» = true ∧
     participant «rava» = true) ∧
    (answer «rabbi-shimon-b-abba» second declare → (first «rabbi-yehoshua-b-levi» expert declare ↔ expert)) := by
  refine ⟨by decide, ?_⟩
  unfold first answer at *
  grind

theorem whyExemptionCannotIdentifyCause (expert : Prop) (second : Prop) (declare : Prop) : (participant «rabbah-b-nachmani» = true ∧
     participant «rava» = true) ∧
    (answer «rabbi-shimon-b-abba» second declare → ¬expert → ¬declare ∧ ¬first «rabbi-yehoshua-b-levi» expert declare) := by
  refine ⟨by decide, ?_⟩
  unfold first answer at *
  grind

end Talmud.UnmentionedCompanion
