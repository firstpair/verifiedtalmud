import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.RainAndSealReplies
open Catalog

/- SOURCE: Taanit 4a:11–13.
MODELING: Berekhyah contrasts occasional desirability with constant desirability. The following image similarly replaces intermittent visibility with constant visibility. Compare the paired qualities in two arbitrary situations, without treating one image as the other. -/

def firstLoss (p : Person) (rainWanted : Prop) := p=«rabbi-berekhyah» ∧ ¬rainWanted

def secondLoss (sealVisible : Prop) := ¬sealVisible

def joint (rainWanted : Prop) (sealVisible : Prop) := rainWanted ∧ sealVisible

def attribution11 : List String := ["אמר", "רבי", "ברכיה", "אף", "כנסת", "ישראל", "שאלה", "שלא", "כהוגן", "והקב\"ה", "השיבה", "כהוגן", "שנא'", "(הושע", "ו,", "ג)", "ונדעה", "נרדפה", "לדעת", "את", "ה'", "כשחר", "נכון", "מוצאו", "ויבוא", "כגשם", "לנו"]
def attribution13 : List String := ["ועוד", "שאלה", "שלא", "כהוגן", "אמרה", "לפניו", "רבש\"ע", "(שיר", "השירים", "ח,", "ו)", "שימני", "כחותם", "על", "לבך", "כחותם", "על", "זרועך", "א\"ל", "הקב\"ה", "בתי", "את", "שואלת", "דבר", "שפעמים", "נראה", "ופעמים", "אינו", "נראה", "אבל", "אני", "אעשה", "לך", "דבר", "שנראה", "לעולם", "שנאמר", "(ישעיהו", "מט,", "טז)", "הן", "על", "כפים", "חקותיך:"]

def participant (p : Person) : Bool :=
  if p = «hoshea-(the-prophet)» then decide ((attribution11.drop 13).take 3 = ["(הושע", "ו,", "ג)"]) else
  if p = «isaiah» then decide ((attribution13.drop 37).take 3 = ["(ישעיהו", "מט,", "טז)"]) else
  false

theorem separateImprovements (rainWanted : Prop) (sealVisible : Prop) : (participant «hoshea-(the-prophet)» = true ∧
     participant «isaiah» = true) ∧
    (¬(firstLoss «rabbi-berekhyah» rainWanted ↔ secondLoss sealVisible) ↔ ¬(rainWanted ↔ sealVisible)) := by
  refine ⟨by decide, ?_⟩
  unfold firstLoss secondLoss at *
  grind

theorem oneChangeCanFallShort (rainWanted : Prop) (sealVisible : Prop) : (participant «hoshea-(the-prophet)» = true ∧
     participant «isaiah» = true) ∧
    (firstLoss «rabbi-berekhyah» rainWanted → (¬joint True sealVisible ↔ secondLoss sealVisible)) := by
  refine ⟨by decide, ?_⟩
  unfold firstLoss secondLoss joint at *
  grind

end Talmud.RainAndSealReplies
