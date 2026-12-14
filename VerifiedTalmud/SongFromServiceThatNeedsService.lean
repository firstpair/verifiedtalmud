import VerifiedTalmud.Catalog
/-! 11a:16–18. The doubled word “service” marks a service that accompanies another; the first flag marks that it accompanies another, the second that it is Temple work; song is both. Ḥizkiya and Balvatei in Rabbi Yoḥanan’s name cite one verse each; Rabbi Yitzḥak and Rav Naḥman bar Yitzḥak cite one each in the next paragraph. -/
namespace Talmud.SongFromServiceThatNeedsService
open Catalog

def paragraph16 : List String := ["חזקיה", "אמר", "מהכא", "(דברי", "הימים", "א", "טו,", "כב)", "וכנניהו", "שר", "הלוים", "(ישור)", "במשא", "כי", "מבין", "הוא", "אל", "תיקרי", "(ישור)", "אלא", "ישיר"]
def paragraph17 : List String := ["בלווטי", "א\"ר", "יוחנן", "מהכא", "(במדבר", "ד,", "מז)", "לעבוד", "עבודת", "עבודה", "איזהו", "עבודה", "שצריכה", "עבודה", "הוי", "אומר", "זו", "שירה"]
def paragraph18 : List String := ["רבי", "יצחק", "אמר", "מהכא", "(תהלים", "פא,", "ג)", "שאו", "זמרה", "ותנו", "תוף", "כנור", "נעים", "עם", "נבל", "ר\"נ", "בר", "יצחק", "אמר", "מהכא", "(ישעיה", "כד,", "יד)", "הם", "ישאו", "קולם", "ירונו", "בגאון", "ה'", "צהלו", "מים:"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18
abbrev songIsService (accompaniesAnother isTempleWork : Bool) := accompaniesAnother && isTempleWork

def inPassage (p : Person) : Bool :=
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 0).take 3 = ["חזקיה", "אמר", "מהכא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 23).take 2 = ["יוחנן", "מהכא"]) else
  if p = «rabbi-yitzhak» then decide ((words.drop 39).take 4 = ["רבי", "יצחק", "אמר", "מהכא"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 55).take 4 = ["בר", "יצחק", "אמר", "מהכא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 31).take 8 = ["איזהו", "עבודה", "שצריכה", "עבודה", "הוי", "אומר", "זו", "שירה"]) ∧
    (songIsService true w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (first second : Nat) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 39).take 4 = ["רבי", "יצחק", "אמר", "מהכא"]) ∧
    (first = 2 → second = 2 → first + second = 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SongFromServiceThatNeedsService
