import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 25b:6, 25b:12–13, 25b:14–15. Distinguish checking in the first place from using an existing Passover check. The elder appeals to the sacred quarter to support Ulla against Rabba bar Ulla. Only a completed Passover check activates the disagreement. Model credibility for the container through current sacred contents alone. Restrict the first example to the rest of the year and the second to pressing season. Each lacks one condition even though the other is present. Rabbi Ḥiyya’s school reads the mixture as sacred. Rabbi Elai’s school supplies the case of tevel guarded to set aside libations. Model that purpose as an additional basis during the relevant window. -/
namespace Talmud.TheFieldAndTheSacredQuarter
open Catalog

def paragraph6 : List String := ["ואם", "אמר", "הפרשתי", "לתוכה", "רביעית", "קדש", "נאמן:", "תנן", "התם", "מודין", "בית", "שמאי", "ובית", "הלל", "שבודקין", "לעושי", "פסח", "ואין", "בודקין", "לאוכלי", "תרומה"]
def paragraph12 : List String := ["כדי", "יין", "וכדי", "שמן", "כו':", "תנא", "אין", "נאמנין", "לא", "על", "הקנקנים", "ולא", "על", "התרומה", "קנקנים", "דמאי", "אי", "קנקנים", "דקדש", "מיגו", "דמהימן", "אקדש", "מהימן", "נמי", "אקנקנים", "אלא", "קנקנים", "דתרומה", "פשיטא", "השתא", "אתרומה", "לא", "מהימן", "אקנקנים", "מהימן"]
def paragraph13 : List String := ["אלא", "בריקנים", "דקדש", "ובשאר", "ימות", "השנה", "ובמלאין", "דתרומה", "ובשעת", "הגיתות"]
def paragraph14 : List String := ["תנן", "כדי", "יין", "וכדי", "שמן", "המדומעות", "מאי", "לאו", "מדומעות", "דתרומה", "אמרי", "דבי", "ר'", "חייא", "מדומעות", "דקדש"]
def paragraph15 : List String := ["ומי", "איכא", "דימוע", "לקדש", "אמרי", "דבי", "ר'", "אלעאי", "במטהר", "את", "טבלו", "ליטול", "ממנו", "נסכים:"]
def context25bp10 : List String := ["איבעיא", "להו", "בדק", "לפסחו", "מהו", "שיאכל", "בתרומתו", "עולא", "אמר", "בדק", "לפסחו", "מותר", "לאכול", "בתרומתו", "רבה", "בר", "עולא", "אמר", "בדק", "לפסחו", "אסור", "לאכול", "בתרומתו"]
def context25bp11 : List String := ["א\"ל", "ההוא", "סבא", "לא", "תפלוג", "עליה", "דעולא", "דתנן", "כוותיה", "ואם", "אמר", "הפרשתי", "לתוכה", "רביעית", "קדש", "נאמן", "אלמא", "מדמהימן", "אקדש", "מהימן", "נמי", "אתרומה", "הכא", "נמי", "מדמהימן", "אפסח", "מהימן", "נמי", "אתרומה:"]
def context25bp8 : List String := ["ור'", "חייא", "בר", "אבא", "משמיה", "דעולא", "אמר", "בית", "הפרס", "שנדש", "טהור", "לעושי", "פסח", "לא", "העמידו", "דבריהן", "במקום", "כרת"]
def words : List String := paragraph6 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15

def applies (forPesach transfers : Bool) := forPesach && transfers
def contents (full sacred : Bool) := full && sacred
def flask (full sacred planned : Bool) := contents full (sacred || planned)

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((context25bp10.drop 7).take 1 = ["עולא"]) else
  if p = «rabbah-bar-ulla» then decide ((context25bp10.drop 14).take 3 = ["רבה", "בר", "עולא"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 79).take 1 = ["חייא"]) else
  if p = «school-of-rabbi-elai-libations» then decide ((words.drop 89).take 1 = ["אלעאי"]) else
  false

theorem carryOver (checked rule : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbah-bar-ulla» = true ∧
     (context25bp11.drop 24).take 5 = ["מדמהימן", "אפסח", "מהימן", "נמי", "אתרומה:"] ∧
     (context25bp8.drop 13).take 5 = ["לא", "העמידו", "דבריהן", "במקום", "כרת"] ∧
     (words.drop 0).take 7 = ["ואם", "אמר", "הפרשתי", "לתוכה", "רביעית", "קדש", "נאמן:"] ∧
     (words.drop 14).take 7 = ["שבודקין", "לעושי", "פסח", "ואין", "בודקין", "לאוכלי", "תרומה"]) ∧
    ((applies checked true ≠ applies checked false ↔ checked = true) ∧ applies false rule = false) := by
  refine ⟨by decide, ?_⟩
  cases checked <;> cases rule <;> decide

theorem container (full : Bool) :
    ((words.drop 40).take 6 = ["מיגו", "דמהימן", "אקדש", "מהימן", "נמי", "אקנקנים"] ∧
     (words.drop 57).take 9 = ["בריקנים", "דקדש", "ובשאר", "ימות", "השנה", "ובמלאין", "דתרומה", "ובשעת", "הגיתות"]) ∧
    (contents false true = contents true false ∧ contents full true = full ∧ contents full false = false) := by
  refine ⟨by decide, ?_⟩
  cases full <;> decide

theorem futureLibation (full holy : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «school-of-rabbi-elai-libations» = true ∧
     (words.drop 76).take 6 = ["אמרי", "דבי", "ר'", "חייא", "מדומעות", "דקדש"] ∧
     (words.drop 90).take 6 = ["במטהר", "את", "טבלו", "ליטול", "ממנו", "נסכים:"]) ∧
    (flask full holy true ≠ flask full holy false ↔ full = true ∧ holy = false) := by
  refine ⟨by decide, ?_⟩
  cases full <;> cases holy <;> decide

end Talmud.TheFieldAndTheSacredQuarter
