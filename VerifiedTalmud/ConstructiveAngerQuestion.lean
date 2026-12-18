import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 105b:7-8. The proposed distinction between Rabbi Yehuda and Rabbi Shimon faces an objection that the act may be destructive.
MODEL: Test the constructive prerequisite and own-purpose requirement only, independent of the later ethical question.
-/
namespace Talmud.ConstructiveAngerQuestion
open Catalog

def test (v : Person) (constructive own : Prop) := v=«rabbi-yehudah-b-ilai» ∧ constructive ∨ v=«shimon-bar-yochai» ∧ constructive ∧ own

def attribution8 : List String := ["אימר", "דשמעת", "ליה", "לר'", "יהודה", "במתקן", "במקלקל", "מי", "שמעת", "ליה", "א\"ר", "אבין", "האי", "נמי", "מתקן", "הוא", "דקעביד", "נחת", "רוח", "ליצרו", "וכהאי", "גוונא", "מי", "שרי", "והתניא", "ר\"ש", "בן", "אלעזר", "אומר", "משום", "חילפא", "בר", "אגרא", "שאמר", "משום", "ר'", "יוחנן", "בן", "נורי", "המקרע", "בגדיו", "בחמתו", "והמשבר", "כליו", "בחמתו", "והמפזר", "מעותיו", "בחמתו", "יהא", "בעיניך", "כעובד", "ע\"ז", "שכך", "אומנתו", "של", "יצה\"ר", "היום", "אומר", "לו", "עשה", "כך", "ולמחר", "אומר", "לו", "עשה", "כך", "עד", "שאומר", "לו", "עבוד", "ע\"ז", "והולך", "ועובד", "א\"ר", "אבין", "מאי", "קראה", "(תהלים", "פא,", "י)", "לא", "יהיה", "בך", "אל", "זר", "ולא", "תשתחוה", "לאל", "נכר", "איזהו", "אל", "זר", "שיש", "בגופו", "של", "אדם", "הוי", "אומר", "זה", "יצר", "הרע"]

def participant (p : Person) : Bool :=
  if p = «rabbi-avin-(ravin)» then decide ((attribution8.drop 11).take 2 = ["אבין", "האי"]) else
  if p = «rabbi-shimon-b-elazar» then decide ((attribution8.drop 25).take 3 = ["ר\"ש", "בן", "אלעזר"]) else
  if p = «hilfa-bar-agra» then decide ((attribution8.drop 30).take 3 = ["חילפא", "בר", "אגרא"]) else
  if p = «rabbi-yohanan-b-nuri» then decide ((attribution8.drop 36).take 3 = ["יוחנן", "בן", "נורי"]) else
  false

theorem criterion (c o : Prop) :
    (participant «rabbi-avin-(ravin)» = true ∧
     participant «rabbi-shimon-b-elazar» = true ∧
     participant «hilfa-bar-agra» = true ∧
     participant «rabbi-yohanan-b-nuri» = true) ∧
    (test «rabbi-yehudah-b-ilai» c o ∧ ¬test «shimon-bar-yochai» c o ↔ c ∧ ¬o) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-yehudah-b-ilai»,«shimon-bar-yochai»] at * <;> grind

theorem boundary (c o : Prop) :
    (participant «rabbi-avin-(ravin)» = true ∧
     participant «rabbi-shimon-b-elazar» = true ∧
     participant «hilfa-bar-agra» = true ∧
     participant «rabbi-yohanan-b-nuri» = true) ∧
    ((test «rabbi-yehudah-b-ilai» c o ↔ test «shimon-bar-yochai» c o) ↔ (c → o)) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-yehudah-b-ilai»,«shimon-bar-yochai»] at * <;> grind

end Talmud.ConstructiveAngerQuestion
