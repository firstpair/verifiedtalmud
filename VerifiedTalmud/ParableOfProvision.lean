import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ParableOfProvision
open Catalog

/- SOURCE: Berakhot 32a:11.
MODELING: Read Yohanan's rhetorical question conditionally as a sufficient conjunction within this parable only. Preparation includes feeding and dressing. No universal behavioral law follows. -/

def parable (p : Person) (prepared : Prop) (money : Prop) (place : Prop) (failure : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (prepared ∧ money ∧ place → failure)

def attribution11 : List String := ["אמר", "רבי", "חייא", "בר", "אבא", "אמר", "ר'", "יוחנן", "משל", "לאדם", "אחד", "שהיה", "לו", "בן", "הרחיצו", "וסכו", "והאכילו", "והשקהו", "ותלה", "לו", "כיס", "על", "צוארו", "והושיבו", "על", "פתח", "של", "זונות", "מה", "יעשה", "אותו", "הבן", "שלא", "יחטא"]

def participant (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((attribution11.drop 1).take 4 = ["רבי", "חייא", "בר", "אבא"]) else
  false

theorem whichConditionIsMissing (prepared : Prop) (money : Prop) (place : Prop) (failure : Prop) : (participant «rabbi-chiyya-b-abba» = true) ∧
    (parable «rabbi-yochanan-b-napacha» prepared money place failure → prepared → place → ¬failure → ¬money) := by
  refine ⟨by decide, ?_⟩
  unfold parable at *
  grind

theorem noNecessityFollows (prepared : Prop) (failure : Prop) : (participant «rabbi-chiyya-b-abba» = true) ∧
    (prepared → failure → parable «rabbi-yochanan-b-napacha» prepared False True failure ∧ parable «rabbi-yochanan-b-napacha» prepared True False failure) := by
  refine ⟨by decide, ?_⟩
  unfold parable at *
  grind

end Talmud.ParableOfProvision
