import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 57b:1,5. Compare two three-entry lists as a literary classification. No claim about the predictive force of dreams. -/
namespace Talmud.KingsAndSages
open Catalog

def kings : List String := ["שלשה", "מלכים", "הם", "הרואה", "דוד", "בחלום", "יצפה", "לחסידות", "שלמה", "יצפה", "לחכמה", "אחאב", "ידאג", "מן", "הפורענות"]
def sages : List String := ["שלשה", "חכמים", "הם", "הרואה", "רבי", "בחלום", "יצפה", "לחכמה", "ראב\"ע", "יצפה", "לעשירות", "רבי", "ישמעאל", "בן", "אלישע", "ידאג", "מן", "הפורענות"]

inductive Theme where | piety | wisdom | warning | wealth deriving DecidableEq
open Theme
def king (p : Person) (t : Theme) :=
  (p = «king-david» ∧ t = piety) ∨ (p = «king-solomon» ∧ t = wisdom) ∨ (p = «ahab» ∧ t = warning)
def sage (p : Person) (t : Theme) :=
  (p = «rabi» ∧ t = wisdom) ∨ (p = «rabbi-elazar-b-azaryah» ∧ t = wealth) ∨ (p = «rabbi-yishmael-b-elisha» ∧ t = warning)

def attribution1 : List String := ["אמר", "רבי", "יוחנן", "השכים", "ונפל", "פסוק", "לתוך", "פיו", "הרי", "זה", "נבואה", "קטנה", "תנו", "רבנן", "שלשה", "מלכים", "הם", "הרואה", "דוד", "בחלום", "יצפה", "לחסידות", "שלמה", "יצפה", "לחכמה", "אחאב", "ידאג", "מן", "הפורענות"]
def attribution2 : List String := ["ג'", "נביאים", "הם", "הרואה", "ספר", "מלכים", "יצפה", "לגדולה", "יחזקאל", "יצפה", "לחכמה", "ישעיה", "יצפה", "לנחמה", "ירמיה", "ידאג", "מן", "הפורענות"]
def attribution3 : List String := ["שלשה", "כתובים", "גדולים", "הם", "הרואה", "ספר", "תהלים", "יצפה", "לחסידות", "משלי", "יצפה", "לחכמה", "איוב", "ידאג", "מן", "הפורענות"]
def attribution4 : List String := ["שלשה", "כתובים", "קטנים", "הם", "הרואה", "שיר", "השירים", "בחלום", "יצפה", "לחסידות", "קהלת", "יצפה", "לחכמה", "קינות", "ידאג", "מן", "הפורענות", "הרואה", "מגלת", "אסתר", "נס", "נעשה", "לו"]
def attribution5 : List String := ["שלשה", "חכמים", "הם", "הרואה", "רבי", "בחלום", "יצפה", "לחכמה", "ראב\"ע", "יצפה", "לעשירות", "רבי", "ישמעאל", "בן", "אלישע", "ידאג", "מן", "הפורענות"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution1.drop 1).take 2 = ["רבי", "יוחנן"]) else
  if p = «king-david» then decide ((attribution1.drop 18).take 1 = ["דוד"]) else
  if p = «ahab» then decide ((attribution1.drop 25).take 1 = ["אחאב"]) else
  if p = «ezekiel» then decide ((attribution2.drop 8).take 1 = ["יחזקאל"]) else
  if p = «isaiah» then decide ((attribution2.drop 11).take 1 = ["ישעיה"]) else
  if p = «jeremiah» then decide ((attribution2.drop 14).take 1 = ["ירמיה"]) else
  if p = «book-of-job» then decide ((attribution3.drop 12).take 1 = ["איוב"]) else
  if p = «esther» then decide ((attribution4.drop 19).take 1 = ["אסתר"]) else
  if p = «rabbi-elazar-b-azaryah» then decide ((attribution5.drop 8).take 1 = ["ראב\"ע"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((attribution5.drop 11).take 4 = ["רבי", "ישמעאל", "בן", "אלישע"]) else
  false

theorem matched (k s : Person) :
    (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «king-david» = true ∧
     participant «ahab» = true ∧
     participant «ezekiel» = true ∧
     participant «isaiah» = true ∧
     participant «jeremiah» = true ∧
     participant «book-of-job» = true ∧
     participant «esther» = true ∧
     participant «rabbi-elazar-b-azaryah» = true ∧
     participant «rabbi-yishmael-b-elisha» = true) ∧
    ((∃ t, king k t ∧ sage s t) ↔ (k = «king-solomon» ∧ s = «rabi») ∨ (k = «ahab» ∧ s = «rabbi-yishmael-b-elisha»)) := by
  refine ⟨by decide, ?_⟩
  unfold king sage
  constructor
  · rintro ⟨t,h⟩
    grind
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact ⟨wisdom,by decide⟩
    · exact ⟨warning,by decide⟩

theorem unmatched : (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «king-david» = true ∧
     participant «ahab» = true ∧
     participant «ezekiel» = true ∧
     participant «isaiah» = true ∧
     participant «jeremiah» = true ∧
     participant «book-of-job» = true ∧
     participant «esther» = true ∧
     participant «rabbi-elazar-b-azaryah» = true ∧
     participant «rabbi-yishmael-b-elisha» = true) ∧
    (king «king-david» piety ∧ sage «rabbi-elazar-b-azaryah» wealth ∧
    (∀ p, ¬ king p wealth) ∧ (∀ p, ¬ sage p piety)) := by
  refine ⟨by decide, ?_⟩
  simp [king,sage]

theorem repeatedWarning : (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «king-david» = true ∧
     participant «ahab» = true ∧
     participant «ezekiel» = true ∧
     participant «isaiah» = true ∧
     participant «jeremiah» = true ∧
     participant «book-of-job» = true ∧
     participant «esther» = true ∧
     participant «rabbi-elazar-b-azaryah» = true ∧
     participant «rabbi-yishmael-b-elisha» = true) ∧
    (kings.drop 12 = sages.drop 15 ∧ kings.drop 12 = ["ידאג","מן","הפורענות"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KingsAndSages
