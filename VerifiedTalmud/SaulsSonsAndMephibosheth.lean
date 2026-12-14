import VerifiedTalmud.Catalog
/-! 79a:5–8. The first flag marks the sons of the sinner, the second a public desecration of God’s name; only the desecration sets the verse aside, says Rabbi Yoḥanan. The first flag records that the Ark held him, the second that the king prayed beforehand that it would not. Rav Ḥana bar Ketina, who asked, has no catalog entry. -/
namespace Talmud.SaulsSonsAndMephibosheth
open Catalog

def paragraph5 : List String := ["מתיב", "רב", "חנא", "בר", "קטינא", "(שמואל", "ב", "כא,", "ז)", "ויחמול", "המלך", "על", "מפיבושת", "בן", "יהונתן", "בן", "שאול", "שלא", "העבירו"]
def paragraph6 : List String := ["וכי", "משוא", "פנים", "יש", "בדבר", "אלא", "שהעבירו", "וקלטו", "ובקש", "עליו", "רחמים", "ופלטו", "ואכתי", "משוא", "פנים", "יש", "בדבר", "אלא", "שבקש", "רחמים", "שלא", "יקלטנו", "הארון"]
def paragraph7 : List String := ["והא", "כתיב", "(דברים", "כד,", "טז)", "לא", "יומתו", "אבות", "על", "בנים", "וגו'", "אמר", "רבי", "חייא", "בר", "אבא", "אמר", "רבי", "יוחנן", "מוטב", "שתעקר", "אות", "אחת", "מן", "התורה", "ואל", "יתחלל", "שם", "שמים", "בפרהסיא"]
def paragraph8 : List String := ["(שמואל", "ב", "כא,", "י)", "ותקח", "רצפה", "בת", "איה", "את", "השק", "ותטהו", "לה", "אל", "הצור", "מתחלת", "קציר", "עד", "נתך", "מים", "עליהם", "מן", "השמים", "ולא", "נתנה", "עוף", "השמים", "לנוח", "עליהם", "יומם", "וחית", "השדה", "לילה", "והא", "כתיב", "(דברים", "כא,", "כג)", "לא", "תלין", "נבלתו", "על", "העץ"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
abbrev executed (sonsOfSinner publicDesecration : Bool) := sonsOfSinner && publicDesecration
abbrev spared (arkHeldHim prayedFirst : Bool) := !arkHeldHim || prayedFirst

def inPassage (p : Person) : Bool :=
  if p = «mefiboshet» then decide ((words.drop 12).take 3 = ["מפיבושת", "בן", "יהונתן"]) else
  if p = «jonathan1» then decide ((words.drop 14).take 3 = ["יהונתן", "בן", "שאול"]) else
  if p = «king-saul» then decide ((words.drop 15).take 3 = ["בן", "שאול", "שלא"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 55).take 4 = ["חייא", "בר", "אבא", "אמר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 58).take 4 = ["אמר", "רבי", "יוחנן", "מוטב"]) else
  if p = «rizpah-the-daughter-of-aiyah» then decide ((words.drop 77).take 3 = ["רצפה", "בת", "איה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «mefiboshet» = true ∧
     inPassage «jonathan1» = true ∧
     inPassage «king-saul» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rizpah-the-daughter-of-aiyah» = true ∧
     (words.drop 61).take 6 = ["מוטב", "שתעקר", "אות", "אחת", "מן", "התורה"]) ∧
    (executed s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (p : Bool) :
    (inPassage «mefiboshet» = true ∧
     inPassage «jonathan1» = true ∧
     inPassage «king-saul» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rizpah-the-daughter-of-aiyah» = true ∧
     (words.drop 37).take 5 = ["שבקש", "רחמים", "שלא", "יקלטנו", "הארון"]) ∧
    (spared false p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.SaulsSonsAndMephibosheth
