import VerifiedTalmud.Catalog
/-! 24a:9–11. The first flag marks flour in one vessel, the second that the parts touch. One may not bring a tenth in two vessels and remove a handful from one for both. The flags are as before. Abaye says the permitted single vessel is like a chicken trough whose parts touch, so only the touching case is settled; parts that do not touch remain in question. -/
namespace Talmud.TenthInTwoVessels
open Catalog

def paragraph9 : List String := ["מאי", "הוי", "עלה", "אמר", "רבא", "ת\"ש", "דתניא", "(ויקרא", "ו,", "ח)", "והרים", "ממנו", "מן", "המחובר", "שלא", "יביא", "עשרון", "בשני", "כלים", "ויקמוץ", "הא", "בכלי", "אחד", "דומיא", "דשני", "כלים", "קמיץ"]
def paragraph10 : List String := ["א\"ל", "אביי", "דילמא", "שני", "כלים", "ה\"ד", "כגון", "קפיזא", "בקבא", "דאע\"ג", "דעריבי", "מעילאי", "כיון", "דמיפסק", "מחיצתא", "דקפיזא", "מתתא"]
def paragraph11 : List String := ["הא", "כלי", "אחד", "דומיא", "דב'", "כלים", "ה\"ד", "כגון", "עריבתה", "של", "תרנגולין", "ואע\"ג", "דמיפסקן", "מחיצתא", "הא", "נגיע", "אבל", "הכא", "דלא", "נגיע", "כלל", "תיבעי", "לך"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev settledValid (oneVessel touching : Bool) : Bool := oneVessel && touching

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 3 = ["עלה", "אמר", "רבא"]) else
  if p = «abaye» then decide ((words.drop 28).take 2 = ["אביי", "דילמא"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 14).take 6 = ["שלא", "יביא", "עשרון", "בשני", "כלים", "ויקמוץ"]) ∧
    (settledValid false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 51).take 4 = ["כגון", "עריבתה", "של", "תרנגולין"]) ∧
    (settledValid true t = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TenthInTwoVessels
