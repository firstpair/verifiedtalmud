import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.BathhouseSpeech
open Catalog
set_option autoImplicit false

def permitted (p : Person) (i s : Prop) := p=«abaye» ∧ ¬(i ∧ s)

def attribution1 : List String := ["מתני׳", "שאל", "פרוקלוס", "בן", "פלוספוס", "את", "ר\"ג", "בעכו", "שהיה", "רוחץ", "במרחץ", "של", "אפרודיטי", "אמר", "ליה", "כתוב", "בתורתכם", "(דברים", "יג,", "יח)", "לא", "ידבק", "בידך", "מאומה", "מן", "החרם", "מפני", "מה", "אתה", "רוחץ", "במרחץ", "של", "אפרודיטי"]
def attribution4 : List String := ["גמ׳", "והיכי", "עביד", "הכי", "והאמר", "רבה", "בר", "בר", "חנה", "אמר", "רבי", "יוחנן", "בכל", "מקום", "מותר", "להרהר", "חוץ", "מבית", "המרחץ", "ומבית", "הכסא"]

def participant (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((attribution1.drop 6).take 1 = ["ר\"ג"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((attribution4.drop 5).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution4.drop 10).take 2 = ["רבי", "יוחנן"]) else
  false

theorem language (i : Prop) : (participant «rabban-gamliel» = true ∧
     participant «rabbah-bar-bar-chanah» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    (¬(permitted «abaye» i True ↔ permitted «abaye» i False) ↔ i) := by
  refine ⟨by decide, ?_⟩
  unfold permitted at *
  grind

theorem time (i s : Prop) (h : permitted «abaye» i s) (a : s) : (participant «rabban-gamliel» = true ∧
     participant «rabbah-bar-bar-chanah» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    (¬i ∧ ¬permitted «abaye» (¬i) s) := by
  refine ⟨by decide, ?_⟩
  unfold permitted at *
  grind

end Talmud.BathhouseSpeech
