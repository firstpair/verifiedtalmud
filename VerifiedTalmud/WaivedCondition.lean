import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.WaivedCondition
open Catalog

/- SOURCE: Gittin 74b:7–11.
MODELING: Compare Yohanan's rejection of a naked waiver in the divorce case with the benefit-directed vow in the reply. Treat actual payment as fulfillment and the purpose of the vow as dispensable when no longer needed. -/

def divorce (p : Person) (paid : Prop) := p=«rabbi-yochanan-b-napacha» ∧ paid

def benefit (paid : Prop) (waived : Prop) (needed : Prop) := paid ∨ (waived ∧ ¬needed)

def attribution7 : List String := ["בעא", "מיניה", "רבי", "אסי", "מרבי", "יוחנן", "הרי", "זה", "גיטך", "על", "מנת", "שתתני", "לי", "מאתים", "זוז", "וחזר", "ואמר", "לה", "מחולים", "לך", "מהו"]
def attribution8 : List String := ["תיבעי", "לרבנן", "תיבעי", "לרשב\"ג"]
def attribution10 : List String := ["איתיביה", "האומר", "לחבירו", "קונם", "שאתה", "נהנה", "לי", "אם", "אי", "אתה", "נותן", "לבני", "כור", "אחד", "של", "חטין", "ושתי", "חביות", "של", "יין", "ר\"מ", "אומר", "אסור", "עד", "שיתן", "וחכמים", "אומרים", "אף", "זה", "יכול", "להתיר", "את", "נדרו", "שלא", "ע\"פ", "חכם", "ואומר", "הריני", "כאילו", "התקבלתי"]

def participant (p : Person) : Bool :=
  if p = «rabbi-assi» then decide ((attribution7.drop 2).take 2 = ["רבי", "אסי"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((attribution8.drop 3).take 1 = ["לרשב\"ג"]) else
  if p = «rabbi-meir» then decide ((attribution10.drop 20).take 1 = ["ר\"מ"]) else
  false

theorem effectiveWaiverGap (paid : Prop) (waived : Prop) (needed : Prop) : (participant «rabbi-assi» = true ∧
     participant «rabban-shimon-b-gamliel-(ii)» = true ∧
     participant «rabbi-meir» = true) ∧
    (benefit paid waived needed ∧ ¬divorce «rabbi-yochanan-b-napacha» paid ↔ waived ∧ ¬paid ∧ ¬needed) := by
  refine ⟨by decide, ?_⟩
  unfold divorce benefit at *
  grind

theorem continuedNeed (paid : Prop) (waived : Prop) (needed : Prop) : (participant «rabbi-assi» = true ∧
     participant «rabban-shimon-b-gamliel-(ii)» = true ∧
     participant «rabbi-meir» = true) ∧
    (needed → (divorce «rabbi-yochanan-b-napacha» paid ↔ benefit paid waived needed)) := by
  refine ⟨by decide, ?_⟩
  unfold divorce benefit at *
  grind

end Talmud.WaivedCondition
