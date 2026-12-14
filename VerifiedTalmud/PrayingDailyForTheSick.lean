import VerifiedTalmud.Catalog
/-! 16a:11–13. The first flag marks daily judgment, which Rabbi Yosei derives from “each day in its day”. Rabbi Yitzḥak said crying out helps a person both before and after the verdict; without either reason daily prayer would not avail. -/
namespace Talmud.PrayingDailyForTheSick
open Catalog

def paragraph11 : List String := ["אלא", "א\"ר", "חסדא", "טעמיה", "דר'", "יוסי", "מהכא", "(מלכים", "א", "ח,", "נט)", "לעשות", "משפט", "עבדו", "ומשפט", "עמו", "ישראל", "דבר", "יום", "ביומו"]
def paragraph12 : List String := ["וא\"ר", "חסדא", "מלך", "וצבור", "מלך", "נכנס", "תחלה", "לדין", "שנאמר", "לעשות", "משפט", "עבדו", "ומשפט", "עמו", "ישראל", "מ\"ט", "איבעית", "אימא", "לאו", "אורח", "ארעא", "למיתב", "מלכא", "אבראי", "ואיבעית", "אימא", "מקמי", "דליפוש", "חרון", "אף"]
def paragraph13 : List String := ["א\"ר", "יוסף", "כמאן", "מצלינן", "האידנא", "אקצירי", "ואמריעי", "כמאן", "כר'", "יוסי", "ואיבעית", "אימא", "לעולם", "כרבנן", "וכדר'", "יצחק", "דא\"ר", "יצחק", "יפה", "צעקה", "לאדם", "בין", "קודם", "גזר", "דין", "בין", "לאחר", "גזר", "דין"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev prayerAvails (judgedDaily cryHelpsAfterVerdict : Bool) := judgedDaily || cryHelpsAfterVerdict

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 2).take 1 = ["חסדא"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 5).take 1 = ["יוסי"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 51).take 1 = ["יוסף"]) else
  if p = «rabbi-yitzhak» then decide ((words.drop 65).take 1 = ["יצחק"]) else
  false

theorem textualCase  :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 17).take 3 = ["דבר", "יום", "ביומו"]) ∧
    (prayerAvails true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 68).take 9 = ["יפה", "צעקה", "לאדם", "בין", "קודם", "גזר", "דין", "בין", "לאחר"]) ∧
    (prayerAvails false true = true ∧ prayerAvails false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PrayingDailyForTheSick
