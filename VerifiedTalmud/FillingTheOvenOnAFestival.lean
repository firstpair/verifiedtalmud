import VerifiedTalmud.Catalog
/-! 17a:9–10. The first flag marks baking for today, the second for the next festival day. The first flag marks that bread bakes better in a full oven, the second the ruling. -/
namespace Talmud.FillingTheOvenOnAFestival
open Catalog

def paragraph9 : List String := ["תנו", "רבנן", "אין", "אופין", "מיום", "טוב", "לחברו", "באמת", "אמרו", "ממלאה", "אשה", "כל", "הקדרה", "בשר", "אע\"פ", "שאינה", "צריכה", "אלא", "לחתיכה", "אחת", "ממלא", "נחתום", "חבית", "של", "מים", "אע\"פ", "שאינו", "צריך", "אלא", "לקיתון", "אחד", "אבל", "לאפות", "אינו", "אופה", "אלא", "מה", "שצריך", "לו"]
def paragraph10 : List String := ["ר'", "שמעון", "בן", "אלעזר", "אומר", "ממלאה", "אשה", "כל", "התנור", "פת", "מפני", "שהפת", "נאפת", "יפה", "בזמן", "שהתנור", "מלא", "אמר", "רבא", "הלכה", "כרבי", "שמעון", "בן", "אלעזר"]

def words : List String := paragraph9 ++ paragraph10
abbrev bakeAllowed (forToday forNextFestivalDay : Bool) := forToday && !forNextFestivalDay
abbrev fillOven (bakesBetterFull simeonRuling : Bool) := bakesBetterFull && simeonRuling

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 40).take 4 = ["שמעון", "בן", "אלעזר", "אומר"]) else
  if p = «rava» then decide ((words.drop 56).take 3 = ["אמר", "רבא", "הלכה"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «rava» = true ∧
     (words.drop 2).take 5 = ["אין", "אופין", "מיום", "טוב", "לחברו"]) ∧
    (bakeAllowed true n = !n) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «rava» = true ∧
     (words.drop 44).take 5 = ["ממלאה", "אשה", "כל", "התנור", "פת"]) ∧
    (fillOven true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.FillingTheOvenOnAFestival
