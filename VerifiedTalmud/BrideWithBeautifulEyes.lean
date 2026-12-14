import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 24a:12–13. The leaders are the “eyes of the congregation”; when they err the whole people is examined. The first flag marks the bride, the second that her eyes are beautiful. -/
namespace Talmud.BrideWithBeautifulEyes
open Catalog

def paragraph12 : List String := ["דבי", "נשיאה", "גזר", "תעניתא", "ולא", "אתא", "מיטרא", "תנא", "להו", "אושעיא", "זעירא", "דמן", "חברייא", "(במדבר", "טו,", "כד)", "והיה", "אם", "מעיני", "העדה", "נעשתה", "לשגגה"]
def paragraph13 : List String := ["משל", "לכלה", "שהיא", "בבית", "אביה", "כל", "זמן", "שעיניה", "יפות", "אין", "כל", "גופה", "צריכה", "בדיקה", "עיניה", "טרוטות", "כל", "גופה", "צריכה", "בדיקה"]

def words : List String := paragraph12 ++ paragraph13
abbrev needsExamination (isBride eyesBeautiful : Bool) := isBride && !eyesBeautiful

def inPassage (p : Person) : Bool :=
  if p = «oshaya-zeira-of-havraya» then decide ((words.drop 9).take 4 = ["אושעיא", "זעירא", "דמן", "חברייא"]) else
  false

theorem textualCase  :
    (inPassage «oshaya-zeira-of-havraya» = true ∧
     (words.drop 16).take 6 = ["והיה", "אם", "מעיני", "העדה", "נעשתה", "לשגגה"]) ∧
    (needsExamination true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    (inPassage «oshaya-zeira-of-havraya» = true ∧
     (words.drop 27).take 9 = ["כל", "זמן", "שעיניה", "יפות", "אין", "כל", "גופה", "צריכה", "בדיקה"]) ∧
    (needsExamination true e = !e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.BrideWithBeautifulEyes
