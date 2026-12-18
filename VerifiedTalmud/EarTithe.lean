import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.EarTithe
open Catalog

/- SOURCE: Berakhot 47a:15–16.
MODELING: Lakish’s first-tithe example requires removal of the tithe’s own teruma. Model the exemption from the larger portion in the stalk case only. Do not decide Pappa’s further question here. -/

def covered (p : Person) (stalk : Prop) (ownRemoved : Prop) (greaterRemoved : Prop) := p=«rabbi-shimon-b-lakish» ∧ (ownRemoved ∧ (stalk ∨ greaterRemoved))

def attribution15 : List String := ["מעשר", "ראשון", "שנטלה", "תרומתו:", "פשיטא", "לא", "צריכא", "אלא", "שהקדימו", "בשבלים", "והפריש", "ממנו", "תרומת", "מעשר", "ולא", "הפריש", "ממנו", "תרומה", "גדולה", "וכדר'", "אבהו", "דאמר", "ר'", "אבהו", "אמר", "ריש", "לקיש", "מעשר", "ראשון", "שהקדימו", "בשבלים", "פטור", "מתרומה", "גדולה", "שנאמר", "(במדבר", "יח,", "כו)", "והרמותם", "ממנו", "תרומת", "ה'", "מעשר", "מן", "המעשר", "מעשר", "מן", "המעשר", "אמרתי", "לך", "ולא", "תרומה", "גדולה", "ותרומת", "מעשר", "מן", "המעשר"]
def attribution16 : List String := ["אמר", "ליה", "רב", "פפא", "לאביי", "אי", "הכי", "אפילו", "הקדימו", "בכרי", "נמי", "אמר", "ליה", "עליך", "אמר", "קרא"]

def participant (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((attribution15.drop 21).take 3 = ["דאמר", "ר'", "אבהו"]) else
  if p = «rav-pappa» then decide ((attribution16.drop 2).take 2 = ["רב", "פפא"]) else
  if p = «abaye» then decide ((attribution16.drop 4).take 1 = ["לאביי"]) else
  false

theorem criterion (stalk : Prop) (ownRemoved : Prop) (greaterRemoved : Prop) : (participant «rabbi-abahu» = true ∧
     participant «rav-pappa» = true ∧
     participant «abaye» = true) ∧
    (covered «rabbi-shimon-b-lakish» stalk ownRemoved greaterRemoved ∧ ¬covered «rabbi-shimon-b-lakish» False ownRemoved greaterRemoved ↔ stalk ∧ ownRemoved ∧ ¬greaterRemoved) := by
  refine ⟨by decide, ?_⟩
  unfold covered at *
  grind

theorem consequence (stalk : Prop) (ownRemoved : Prop) (greaterRemoved : Prop) (h : stalk) : (participant «rabbi-abahu» = true ∧
     participant «rav-pappa» = true ∧
     participant «abaye» = true) ∧
    (covered «rabbi-shimon-b-lakish» stalk ownRemoved greaterRemoved ↔ ownRemoved) := by
  refine ⟨by decide, ?_⟩
  unfold covered at *
  grind

end Talmud.EarTithe
