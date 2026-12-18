import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.DifferentLessons
open Catalog

/- SOURCE: Zevachim 30b:10–12.
MODELING: Rabbi explains different access to the pair of formulations. Compare directly taught versions against a two-version record, without resolving textual priority. -/

def lesson (p : Person) (heard : Nat) (reported : Nat) (gap : Nat) := p=rabi ∧ reported=2 ∧ 1≤heard ∧ heard+gap=reported

def attribution10 : List String := ["אמר", "לפניו", "רבי", "שמעון", "ברבי", "לא", "משנתינו", "היא", "לאכול", "כזית", "בחוץ", "כזית", "למחר", "כזית", "למחר", "כזית", "בחוץ", "כחצי", "זית", "בחוץ", "כחצי", "זית", "למחר", "כחצי", "זית", "למחר", "כחצי", "זית", "בחוץ", "פסול", "ואין", "בו", "כרת", "הא", "אידך", "עירוב", "מחשבות", "הוי"]
def attribution11 : List String := ["א\"ל", "הוא", "שאל", "בי", "דבר", "חכמה", "ואת", "אמרת", "משנתינו", "לדידך", "דאתניתך", "תרתי", "לא", "קשיא", "לך"]

def participant (p : Person) : Bool :=
  if p = «rabbi-shimon-b-rabbi» then decide ((attribution10.drop 2).take 3 = ["רבי", "שמעון", "ברבי"]) else
  if p = «levi-b-sisi» then decide ((attribution11.drop 1).take 5 = ["הוא", "שאל", "בי", "דבר", "חכמה"]) else
  false

theorem onlyPossibleDeficit (heard : Nat) (reported : Nat) (gap : Nat) : (participant «rabbi-shimon-b-rabbi» = true ∧
     participant «levi-b-sisi» = true) ∧
    (lesson rabi heard reported gap → (0<gap ↔ heard=1 ∧ gap=1)) := by
  refine ⟨by decide, ?_⟩
  unfold lesson at *
  grind

theorem comparingPupils (heard : Nat) (other gap gapOther : Nat) : (participant «rabbi-shimon-b-rabbi» = true ∧
     participant «levi-b-sisi» = true) ∧
    (lesson rabi heard 2 gap → lesson rabi other 2 gapOther → gapOther<gap → heard=1 ∧ other=2) := by
  refine ⟨by decide, ?_⟩
  unfold lesson at *
  grind

end Talmud.DifferentLessons
