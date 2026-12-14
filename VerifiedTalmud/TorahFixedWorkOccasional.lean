import VerifiedTalmud.Catalog
/-! 35b:7–10. The record stores the outcome Abaye reports for those who followed each tanna: combining Torah with work, or Torah alone. Rava accordingly tells his students to stay away in Nisan and Tishrei. The first flag marks Torah made fixed, the second work made fixed. The early generations fixed their Torah and not their work; the later ones did the reverse and kept neither. -/
namespace Talmud.TorahFixedWorkOccasional
open Catalog

def paragraph7 : List String := ["ר\"ש", "בן", "יוחי", "אומר", "אפשר", "אדם", "חורש", "בשעת", "חרישה", "וזורע", "בשעת", "זריעה", "וקוצר", "בשעת", "קצירה", "ודש", "בשעת", "דישה", "וזורה", "בשעת", "הרוח", "תורה", "מה", "תהא", "עליה", "אלא", "בזמן", "שישראל", "עושין", "רצונו", "של", "מקום", "מלאכתן", "נעשית", "ע\"י", "אחרים", "שנא'", "(ישעיהו", "סא,", "ה)", "ועמדו", "זרים", "ורעו", "צאנכם", "וגו'", "ובזמן", "שאין", "ישראל", "עושין", "רצונו", "של", "מקום", "מלאכתן", "נעשית", "ע\"י", "עצמן", "שנא'", "(דברים", "יא,", "יד)", "ואספת", "דגנך", "ולא", "עוד", "אלא", "שמלאכת", "אחרים", "נעשית", "על", "ידן", "שנא'", "(דברים", "כח,", "מח)", "ועבדת", "את", "אויביך", "וגו'"]
def paragraph8 : List String := ["אמר", "אביי", "הרבה", "עשו", "כרבי", "ישמעאל", "ועלתה", "בידן", "כר'", "שמעון", "בן", "יוחי", "ולא", "עלתה", "בידן"]
def paragraph9 : List String := ["א\"ל", "רבא", "לרבנן", "במטותא", "מינייכו", "ביומי", "ניסן", "וביומי", "תשרי", "לא", "תתחזו", "קמאי", "כי", "היכי", "דלא", "תטרדו", "במזונייכו", "כולא", "שתא:"]
def paragraph10 : List String := ["אמר", "רבה", "בר", "בר", "חנה", "א\"ר", "יוחנן", "משום", "רבי", "יהודה", "בר'", "אלעאי", "בא", "וראה", "שלא", "כדורות", "הראשונים", "דורות", "האחרונים", "דורות", "הראשונים", "עשו", "תורתן", "קבע", "ומלאכתן", "עראי", "זו", "וזו", "נתקיימה", "בידן", "דורות", "האחרונים", "שעשו", "מלאכתן", "קבע", "ותורתן", "עראי", "זו", "וזו", "לא", "נתקיימה", "בידן"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10
abbrev succeeded (p : Person) : Option Bool := if p = «rabbi-yishmael-b-elisha» then some true else if p = «shimon-bar-yochai» then some false else none
abbrev bothEndured (torahFixed workFixed : Bool) := torahFixed && !workFixed

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 87).take 5 = ["שמעון", "בן", "יוחי", "ולא", "עלתה"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 82).take 3 = ["כרבי", "ישמעאל", "ועלתה"]) else
  if p = «abaye» then decide ((words.drop 78).take 4 = ["אמר", "אביי", "הרבה", "עשו"]) else
  if p = «rava» then decide ((words.drop 94).take 3 = ["רבא", "לרבנן", "במטותא"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 112).take 5 = ["אמר", "רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 118).take 4 = ["יוחנן", "משום", "רבי", "יהודה"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 119).take 3 = ["משום", "רבי", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 80).take 6 = ["הרבה", "עשו", "כרבי", "ישמעאל", "ועלתה", "בידן"]) ∧
    (succeeded «rabbi-yishmael-b-elisha» = some true ∧ succeeded «shimon-bar-yochai» = some false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 131).take 11 = ["דורות", "הראשונים", "עשו", "תורתן", "קבע", "ומלאכתן", "עראי", "זו", "וזו", "נתקיימה", "בידן"]) ∧
    (bothEndured true false = true ∧ bothEndured false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.TorahFixedWorkOccasional
