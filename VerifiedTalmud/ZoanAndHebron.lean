import VerifiedTalmud.Catalog
/-! 112a:6–7. Five ten-thousands of kor, against seventy kor in settled Zoan, which Rabbi Meir saw matched in the Beit She’an valley. No land is better than Egypt, and no part of Egypt better than Zoan. The first flag is that the place is in Egypt; the second that it is Zoan. -/
namespace Talmud.ZoanAndHebron
open Catalog

def paragraph6 : List String := ["תנו", "רבנן", "בברכותיה", "של", "ארץ", "ישראל", "בית", "סאה", "עושה", "חמשת", "ריבוא", "כורין", "בישיבתה", "של", "צוען", "בית", "סאה", "עושה", "שבעים", "כורין", "דתניא", "אמר", "רבי", "מאיר", "אני", "ראיתי", "בבקעת", "בית", "שאן", "בית", "סאה", "עושה", "שבעים", "כורין"]
def paragraph7 : List String := ["ואין", "לך", "מעולה", "בכל", "ארצות", "יותר", "מארץ", "מצרים", "שנאמר", "(בראשית", "יג,", "י)", "כגן", "ה'", "כארץ", "מצרים", "ואין", "לך", "מעולה", "בכל", "ארץ", "מצרים", "יותר", "מצוען", "דהוו", "מרבו", "בה", "מלכים", "דכתיב", "(ישעיהו", "ל,", "ד)", "כי", "היו", "בצוען", "שריו", "ואין", "לך", "טרשים", "בכל", "א\"י", "יותר", "מחברון", "דהוו", "קברי", "בה", "שיכבי"]

def words : List String := paragraph6 ++ paragraph7
abbrev blessedYield : Nat := 5 * 10000
abbrev zoanYield : Nat := 70
abbrev best (inEgypt isZoan : Bool) : Bool := inEgypt && isZoan

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 22).take 2 = ["רבי", "מאיר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 6).take 6 = ["בית", "סאה", "עושה", "חמשת", "ריבוא", "כורין"]) ∧
    (blessedYield = 50000 ∧ zoanYield * 700 < blessedYield) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (z : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 34).take 8 = ["ואין", "לך", "מעולה", "בכל", "ארצות", "יותר", "מארץ", "מצרים"]) ∧
    (best true true = true ∧ best false z = false) := by
  refine ⟨by decide, ?_⟩
  cases z <;> decide

end Talmud.ZoanAndHebron
