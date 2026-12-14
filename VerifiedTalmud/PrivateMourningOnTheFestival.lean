import VerifiedTalmud.Catalog
/-! 4a:6–7. The flags mark the mourning case and the case of a bride who became a nidda. The first flag marks a festival, the second a private matter. -/
namespace Talmud.PrivateMourningOnTheFestival
open Catalog

def paragraph6 : List String := ["וכן", "מי", "שפירסה", "אשתו", "נדה", "הוא", "ישן", "בין", "האנשים", "והיא", "ישנה", "בין", "הנשים", "ואין", "מונעין", "תכשיטין", "מן", "הכלה", "כל", "ל'", "יום", "בין", "כך", "ובין", "כך", "לא", "יבעול", "לא", "בערב", "שבת", "ולא", "במוצ\"ש"]
def paragraph7 : List String := ["אמר", "מר", "הוא", "ישן", "בין", "האנשים", "והיא", "ישנה", "בין", "הנשים", "מסייע", "ליה", "לרבי", "יוחנן", "דאמר", "רבי", "יוחנן", "אע\"פ", "שאמרו", "אין", "אבילות", "במועד", "אבל", "דברים", "של", "צינעא", "נוהג"]

def words : List String := paragraph6 ++ paragraph7
abbrev apart (mourning niddah : Bool) := mourning || niddah
abbrev observed (festival privateMatter : Bool) := !festival || privateMatter

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 42).take 4 = ["מסייע", "ליה", "לרבי", "יוחנן"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 5 = ["וכן", "מי", "שפירסה", "אשתו", "נדה"]) ∧
    (apart false n = true ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 54).take 5 = ["אבל", "דברים", "של", "צינעא", "נוהג"]) ∧
    (observed true p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.PrivateMourningOnTheFestival
