import VerifiedTalmud.Catalog
/-! 118b:8–9. The flags mark exile and dwelling in houses. Israel asked that in exile her children live in houses like the weasel, not in the fields. The flags mark richness in mitzvot and belonging to God. Though poor in mitzvot, Israel is His and fit to be saved. -/
namespace Talmud.PoorInMitzvotYetYours
open Catalog

def paragraph8 : List String := ["אמר", "רבי", "שמעון", "בן", "לקיש", "מאי", "דכתיב", "(תהלים", "קיג,", "ט)", "מושיבי", "עקרת", "הבית", "אמרה", "כנסת", "ישראל", "לפני", "הקב\"ה", "רבש\"ע", "שמוני", "בניך", "כחולדה", "זו", "הדרה", "בעיקרי", "בתים:"]
def paragraph9 : List String := ["דרש", "רבא", "מאי", "דכתיב", "(תהלים", "קטז,", "א)", "אהבתי", "כי", "ישמע", "ה'", "אמרה", "כנסת", "ישראל", "רבש\"ע", "אימת", "אני", "אהובה", "לפניך", "בזמן", "שתשמע", "קול", "תחנוני", "דלותי", "ולי", "יהושיע", "אמרה", "כנסת", "ישראל", "לפני", "הקב\"ה", "רבש\"ע", "אע\"פ", "שדלה", "אני", "במצות", "לך", "אני", "ולי", "נאה", "להושיע"]

def words : List String := paragraph8 ++ paragraph9
abbrev likeTheWeasel (inExile dwellsInHouses : Bool) : Bool := inExile && dwellsInHouses
abbrev fitToSave (richInMitzvot isYours : Bool) : Bool := richInMitzvot || isYours

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 0).take 5 = ["אמר", "רבי", "שמעון", "בן", "לקיש"]) else
  if p = «rava» then decide ((words.drop 26).take 2 = ["דרש", "רבא"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rava» = true ∧
     (words.drop 19).take 6 = ["שמוני", "בניך", "כחולדה", "זו", "הדרה", "בעיקרי"]) ∧
    (likeTheWeasel true true = true ∧ likeTheWeasel e false = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rava» = true ∧
     (words.drop 59).take 8 = ["שדלה", "אני", "במצות", "לך", "אני", "ולי", "נאה", "להושיע"]) ∧
    (fitToSave false true = true ∧ fitToSave r true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.PoorInMitzvotYetYours
