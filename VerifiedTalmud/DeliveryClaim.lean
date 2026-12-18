import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.DeliveryClaim
open Catalog

/- SOURCE: Gittin 14b:13–15.
MODELING: Model the proposed reading through Rabbi in Meir’s name. Assume the recipient remains alive. Distinguish acquisition on instruction from fulfillment after death. -/

def result (r p : Person) (died acquired fulfill : Prop) := r=rabi ∧ p=«rabbi-meir» ∧ ¬acquired ∧ (died ↔ fulfill)

def attribution13 : List String := ["מאי", "לאו", "בהא", "קמיפלגי", "דת\"ק", "סבר", "הולך", "לאו", "כזכי", "ור'", "נתן", "ור'", "יעקב", "נמי", "הולך", "לאו", "כזכי", "ואע\"ג", "דמית", "לא", "אמרינן", "מצוה", "לקיים", "דברי", "המת", "ויש", "אומרים", "הולך", "כזכי"]
def attribution15 : List String := ["וחכמים", "אומרים", "יחלוקו", "מספקא", "להו", "וכאן", "אמרו", "שודא", "עדיף", "ורבי", "שמעון", "הנשיא", "מעשה", "אתא", "לאשמועי'"]

def participant (p : Person) : Bool :=
  if p = «rabbi-natan-habavli» then decide ((attribution13.drop 9).take 2 = ["ור'", "נתן"]) else
  if p = «rabbi-yaakov-gittin-14b» then decide ((attribution13.drop 11).take 2 = ["ור'", "יעקב"]) else
  if p = «rabbi-shimon-hanasi-gittin» then decide ((attribution15.drop 9).take 3 = ["ורבי", "שמעון", "הנשיא"]) else
  false

theorem pair (a b c d : Prop) (h : result rabi «rabbi-meir» False a b) (k : result rabi «rabbi-meir» True c d) : (participant «rabbi-natan-habavli» = true ∧
     participant «rabbi-yaakov-gittin-14b» = true ∧
     participant «rabbi-shimon-hanasi-gittin» = true) ∧
    ((a ↔ c) ∧ ¬b ∧ d) := by
  refine ⟨by decide, ?_⟩
  unfold result at *
  grind

theorem failCase : (participant «rabbi-natan-habavli» = true ∧
     participant «rabbi-yaakov-gittin-14b» = true ∧
     participant «rabbi-shimon-hanasi-gittin» = true) ∧
    (¬∃ g : Prop → Prop, ∀ d, result rabi «rabbi-meir» d False (g False)) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨g,h⟩
  have a:=h True
  have b:=h False
  unfold result at a b; grind

end Talmud.DeliveryClaim
