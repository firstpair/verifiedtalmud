import VerifiedTalmud.Catalog
/-! 108a:15–16. The first flag is Rav Dimi’s reading, the second that graves were prepared for people in the earth. On his reading God said, I did well to prepare graves for them. On the other reading God said, I did not do well to prepare graves for them, comparing “vayyinaḥem” to God’s relenting from evil. -/
namespace Talmud.GodRegretsOrIsComforted
open Catalog

def paragraph15 : List String := ["(בראשית", "ו,", "ו)", "וינחם", "ה'", "כי", "עשה", "את", "האדם", "בארץ", "כי", "אתא", "רב", "דימי", "אמר", "אמר", "הקב\"ה", "יפה", "עשיתי", "שתקנתי", "להם", "קברות", "בארץ", "מאי", "משמע", "כתיב", "הכא", "וינחם", "ה'", "וכתיב", "התם", "(בראשית", "נ,", "כא)", "וינחם", "אותם", "וידבר", "על", "לבם"]
def paragraph16 : List String := ["ואיכא", "דאמרי", "לא", "יפה", "עשיתי", "שתקנתי", "להם", "קברות", "בארץ", "כתיב", "הכא", "וינחם", "וכתיב", "התם", "(שמות", "לב,", "יד)", "וינחם", "ה'", "על", "הרעה", "אשר", "דבר", "לעשות", "לעמו"]

def words : List String := paragraph15 ++ paragraph16
abbrev approves (dimiReading graves : Bool) : Bool := dimiReading && graves

def inPassage (p : Person) : Bool :=
  if p = «rav-dimi» then decide ((words.drop 12).take 2 = ["רב", "דימי"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rav-dimi» = true ∧
     (words.drop 17).take 6 = ["יפה", "עשיתי", "שתקנתי", "להם", "קברות", "בארץ"]) ∧
    (approves true g = g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (g : Bool) :
    (inPassage «rav-dimi» = true ∧
     (words.drop 41).take 7 = ["לא", "יפה", "עשיתי", "שתקנתי", "להם", "קברות", "בארץ"]) ∧
    (approves false g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.GodRegretsOrIsComforted
