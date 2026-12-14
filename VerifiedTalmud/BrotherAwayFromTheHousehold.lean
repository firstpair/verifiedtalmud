import VerifiedTalmud.Catalog
/-! 144b:4–5. A true flag marks a brother living with the others. Let f be the fixed cost of a household and v the cost that varies with its members. Rav Huna’s saying is read as a shared fixed cost. -/
namespace Talmud.BrotherAwayFromTheHousehold
open Catalog

def paragraph4 : List String := ["תנו", "רבנן", "אחד", "מן", "האחין", "שנטל", "מאתים", "זוז", "ללמוד", "תורה", "או", "ללמוד", "אומנות", "יכולין", "האחין", "לומר", "לו", "אם", "אתה", "אצלנו", "יש", "לך", "מזונות", "אם", "אין", "אתה", "אצלנו", "אין", "לך", "מזונות"]
def paragraph5 : List String := ["וליתבו", "ליה", "כל", "היכא", "דאיתיה", "מסייע", "ליה", "לרב", "הונא", "דאמר", "רב", "הונא", "ברכת", "הבית", "ברובה", "וליתבו", "ליה", "לפי", "ברכת", "הבית", "הכי", "נמי:"]

def words : List String := paragraph4 ++ paragraph5
abbrev maintained (withBrothers : Bool) := withBrothers
abbrev mayRefuse (withBrothers : Bool) := !maintained withBrothers

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 37).take 2 = ["לרב", "הונא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 17).take 13 = ["אם", "אתה", "אצלנו", "יש", "לך", "מזונות", "אם", "אין", "אתה", "אצלנו", "אין", "לך", "מזונות"]) ∧
    (mayRefuse w = true ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (f v : Nat) :
    (inPassage «rav-huna» = true ∧
     (words.drop 42).take 3 = ["ברכת", "הבית", "ברובה"]) ∧
    (f + v ≤ 2 * f + v) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.BrotherAwayFromTheHousehold
