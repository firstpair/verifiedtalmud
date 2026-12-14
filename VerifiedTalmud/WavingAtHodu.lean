import VerifiedTalmud.Catalog
/-! 37b:7–10. Beit Hillel count the beginning and end of the psalm and “please save us”; Beit Shammai add “please grant success.” Rabbi Akiva reports that Rabban Gamliel and Rabbi Yehoshua waved only at “please save us.” To and fro covers the four winds; up and down covers heaven and earth. Rabbi Yosei bar Zevila, the alternative name at the end, is not linked. -/
namespace Talmud.WavingAtHodu
open Catalog

def paragraph7 : List String := ["מתני׳", "והיכן", "היו", "מנענעין", "בהודו", "לה'", "תחילה", "וסוף", "ובאנא", "ה'", "הושיעה", "נא", "דברי", "ב\"ה", "וב\"ש", "אומרין", "אף", "באנא", "ה'", "הצליחה", "נא", "א\"ר", "עקיבא", "צופה", "הייתי", "ברבן", "גמליאל", "ור'", "יהושע", "שכל", "העם", "היו", "מנענעין", "את", "לולביהן", "והם", "לא", "נענעו", "אלא", "באנא", "ה'", "הושיעה", "נא:"]
def paragraph8 : List String := ["גמ׳", "נענוע", "מאן", "דכר", "שמיה", "התם", "קאי", "כל", "לולב", "שיש", "בו", "שלשה", "טפחים", "כדי", "לנענע", "בו", "כשר", "וקאמר", "היכן", "מנענעין"]
def paragraph9 : List String := ["תנן", "התם", "שתי", "הלחם", "ושני", "כבשי", "עצרת", "כיצד", "הוא", "עושה", "מניח", "שתי", "הלחם", "על", "גבי", "שני", "הכבשין", "ומניח", "ידו", "תחתיהן", "ומניף", "ומוליך", "ומביא", "מעלה", "ומוריד", "שנאמר", "(שמות", "כט,", "כז)", "אשר", "הונף", "ואשר", "הורם"]
def paragraph10 : List String := ["א\"ר", "יוחנן", "מוליך", "ומביא", "למי", "שהארבע", "רוחות", "שלו", "מעלה", "ומוריד", "למי", "שהשמים", "והארץ", "שלו", "במערבא", "מתנו", "הכי", "א\"ר", "חמא", "בר", "עוקבא", "א\"ר", "יוסי", "ברבי", "חנינא", "מוליך", "ומביא", "כדי", "לעצור", "רוחות", "רעות", "מעלה", "ומוריד", "כדי", "לעצור", "טללים", "רעים", "א\"ר", "יוסי", "בר", "אבין", "ואיתימא", "ר'", "יוסי", "בר", "זבילא", "זאת", "אומרת"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10
abbrev wavingPoints (hillel : Bool) : Nat := if hillel then 3 else 4
abbrev directions (toAndFro upAndDown : Bool) : Nat := (if toAndFro then 4 else 0) + (if upAndDown then 2 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 22).take 3 = ["עקיבא", "צופה", "הייתי"]) else
  if p = «rabban-gamliel» then decide ((words.drop 25).take 2 = ["ברבן", "גמליאל"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 27).take 4 = ["ור'", "יהושע", "שכל", "העם"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 97).take 4 = ["יוחנן", "מוליך", "ומביא", "למי"]) else
  if p = «rebbi-hamai-b-uqba» then decide ((words.drop 114).take 3 = ["חמא", "בר", "עוקבא"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 118).take 3 = ["יוסי", "ברבי", "חנינא"]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 134).take 4 = ["יוסי", "בר", "אבין", "ואיתימא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabban-gamliel» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rebbi-hamai-b-uqba» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 4).take 8 = ["בהודו", "לה'", "תחילה", "וסוף", "ובאנא", "ה'", "הושיעה", "נא"] ∧
     (words.drop 16).take 5 = ["אף", "באנא", "ה'", "הצליחה", "נא"]) ∧
    (wavingPoints true = 3 ∧ wavingPoints false = wavingPoints true + 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabban-gamliel» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rebbi-hamai-b-uqba» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 98).take 12 = ["מוליך", "ומביא", "למי", "שהארבע", "רוחות", "שלו", "מעלה", "ומוריד", "למי", "שהשמים", "והארץ", "שלו"]) ∧
    (directions true true = 6 ∧ directions true false = 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WavingAtHodu
