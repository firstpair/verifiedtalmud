import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 27b:10–13. The host is identified by the patronymic son of Rabbi Elai. The question is repeated verbatim. Eliezer’s departure is explained by his restraint about reporting a ruling he had not heard. Track the Sukkot-specific objection and the objection to leaving home on any Festival. On the final reading the visit occurred on an ordinary Shabbat. -/
namespace Talmud.EliezerAndYohananSonOfElai
open Catalog

def paragraph10 : List String := ["ת\"ר", "מעשה", "בר'", "אליעזר", "ששבת", "בגליל", "העליון", "בסוכתו", "של", "יוחנן", "ברבי", "אלעאי", "בקיסרי", "ואמרי", "לה", "בקיסריון", "והגיע", "חמה", "לסוכה", "אמר", "לו", "מהו", "שאפרוש", "עליה", "סדין", "אמר", "לו", "אין", "לך", "כל", "שבט", "ושבט", "מישראל", "שלא", "העמיד", "ממנו", "שופט"]
def paragraph11 : List String := ["הגיע", "חמה", "לחצי", "הסוכה", "אמר", "לו", "מהו", "שאפרוש", "עליה", "סדין", "אמר", "לו", "אין", "לך", "כל", "שבט", "ושבט", "מישראל", "שלא", "יצאו", "ממנו", "נביאים", "שבט", "יהודה", "ובנימין", "העמידו", "מלכים", "על", "פי", "נביאים", "הגיע", "חמה", "למרגלותיו", "של", "ר'", "אליעזר", "נטל", "יוחנן", "סדין", "ופירש", "עליה", "הפשיל", "ר'", "אליעזר", "טליתו", "לאחוריו", "ויצא", "לא", "מפני", "שהפליגו", "בדברים", "אלא", "מפני", "שלא", "אמר", "דבר", "שלא", "שמע", "מפי", "רבו", "לעולם"]
def paragraph12 : List String := ["היכי", "עביד", "הכי", "והאמר", "ר'", "אליעזר", "אין", "יוצאין", "מסוכה", "לסוכה", "רגל", "אחר", "הואי"]
def paragraph13 : List String := ["והאמר", "ר'", "אליעזר", "משבח", "אני", "את", "העצלנין", "שאין", "יוצאין", "מבתיהן", "ברגל", "שבת", "הואי"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13
abbrev participants := [«rabbi-eliezer-b-hyrcanus»,«yohanan-son-of-elai»]
abbrev question := (paragraph10.drop 21).take 4
abbrev objections (sukkot festival : Bool) := (sukkot,festival)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 2).take 2 = ["בר'", "אליעזר"]) else
  if p = «yohanan-son-of-elai» then decide ((words.drop 9).take 3 = ["יוחנן", "ברבי", "אלעאי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «yohanan-son-of-elai» = true ∧
     (words.drop 1).take 3 = ["מעשה", "בר'", "אליעזר"] ∧
     (words.drop 7).take 5 = ["בסוכתו", "של", "יוחנן", "ברבי", "אלעאי"] ∧
     (words.drop 21).take 4 = ["מהו", "שאפרוש", "עליה", "סדין"] ∧
     (words.drop 43).take 4 = ["מהו", "שאפרוש", "עליה", "סדין"]) ∧
    (participants.Nodup ∧ question = ["מהו","שאפרוש","עליה","סדין"] ∧ question = (paragraph11.drop 6).take 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «yohanan-son-of-elai» = true ∧
     (words.drop 104).take 7 = ["אין", "יוצאין", "מסוכה", "לסוכה", "רגל", "אחר", "הואי"] ∧
     (words.drop 118).take 6 = ["שאין", "יוצאין", "מבתיהן", "ברגל", "שבת", "הואי"]) ∧
    (objections false true = (false,true) ∧ objections false false = (false,false)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EliezerAndYohananSonOfElai
