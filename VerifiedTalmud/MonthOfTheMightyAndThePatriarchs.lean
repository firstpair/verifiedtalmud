import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 11a:7–8. Fix Tishrei as the month in the account of Solomon and accept the vocabulary of might. Test the identification of the mighty ones with the patriarchs. Check the concluding parallel clauses, including their distinct attributions of merit. -/
namespace Talmud.MonthOfTheMightyAndThePatriarchs
open Catalog

def paragraph7 : List String := ["ר\"א", "אומר", "מנין", "שבתשרי", "נולדו", "אבות", "שנא'", "(מלכים", "א", "ח,", "ב)", "ויקהלו", "אל", "המלך", "שלמה", "כל", "איש", "ישראל", "בירח", "האיתנים", "בחג", "ירח", "שנולדו", "בו", "איתני", "עולם"]
def paragraph8 : List String := ["מאי", "משמע", "דהאי", "איתן", "לישנא", "דתקיפי", "הוא", "כדכתיב", "(במדבר", "כד,", "כא)", "איתן", "מושבך", "ואומר", "(מיכה", "ו,", "ב)", "שמעו", "הרים", "את", "ריב", "ה'", "והאיתנים", "מוסדי", "ארץ", "ואומר", "(שיר", "השירים", "ב,", "ח)", "קול", "דודי", "הנה", "זה", "בא", "מדלג", "על", "ההרים", "מקפץ", "על", "הגבעות", "מדלג", "על", "ההרים", "בזכות", "אבות", "מקפץ", "על", "הגבעות", "בזכות", "אמהות"]

def words : List String := paragraph7 ++ paragraph8
abbrev monthInference (mighty patriarchs : Bool) := mighty && patriarchs

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 0).take 1 = ["ר\"א"]) else
  if p = «king-solomon» then decide ((words.drop 14).take 1 = ["שלמה"]) else
  false


def participant (p : Person) : Bool :=
  if p = «micah» then decide ((paragraph8.drop 14).take 3 = ["(מיכה", "ו,", "ב)"]) else
  false

theorem textualCase (p : Bool) :
    (participant «micah» = true) ∧
    ((inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «king-solomon» = true ∧
     (words.drop 11).take 10 = ["ויקהלו", "אל", "המלך", "שלמה", "כל", "איש", "ישראל", "בירח", "האיתנים", "בחג"] ∧
     (words.drop 21).take 5 = ["ירח", "שנולדו", "בו", "איתני", "עולם"]) ∧
    (monthInference true p = true ↔ p = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    (participant «micah» = true) ∧
    ((inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «king-solomon» = true ∧
     (words.drop 67).take 10 = ["מדלג", "על", "ההרים", "בזכות", "אבות", "מקפץ", "על", "הגבעות", "בזכות", "אמהות"]) ∧
    (paragraph8.reverse.take 10 = ["אמהות","בזכות","הגבעות","על","מקפץ","אבות","בזכות","ההרים","על","מדלג"])) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MonthOfTheMightyAndThePatriarchs
