import VerifiedTalmud.Catalog
/-! 153b:12–13. Code a sin offering as one and stoning as two. The whole Torah is compared to idolatry, where liability needs an act done with one’s own body. The second flag marks such an act, and driving an animal is not one. This is the first of Rava’s two replies. -/
namespace Talmud.DriverBehindHisAnimal
open Catalog

def paragraph12 : List String := ["אמר", "רמי", "בר", "חמא", "המחמר", "אחר", "בהמתו", "בשבת", "בשוגג", "חייב", "חטאת", "במזיד", "חייב", "סקילה", "מאי", "טעמא", "אמר", "רבא", "דאמר", "קרא", "לא", "תעשה", "כל", "מלאכה", "אתה", "ובהמתך", "בהמתו", "דומיא", "דידיה", "מה", "הוא", "בשוגג", "חייב", "חטאת", "במזיד", "חייב", "סקילה", "אף", "בהמתו", "נמי", "בשוגג", "חייב", "חטאת", "במזיד", "חייב", "סקילה"]
def paragraph13 : List String := ["אמר", "רבא", "שתי", "תשובות", "בדבר", "חדא", "דכתיב", "(במדבר", "טו,", "כט)", "תורה", "אחת", "יהיה", "לכם", "לעושה", "בשגגה", "והנפש", "אשר", "תעשה", "ביד", "רמה", "הוקשה", "כל", "התורה", "כולה", "לע\"ז", "מה", "ע\"ז", "דעביד", "מעשה", "בגופיה", "ה\"נ", "עד", "דעביד", "מעשה", "בגופיה"]

def words : List String := paragraph12 ++ paragraph13
abbrev ramiPenalty (unwitting : Bool) : Nat := if unwitting then 1 else 2
abbrev offering (unwitting ownBody : Bool) := unwitting && ownBody

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 1).take 3 = ["רמי", "בר", "חמא"]) else
  if p = «rava» then decide ((words.drop 46).take 4 = ["אמר", "רבא", "שתי", "תשובות"]) else
  false

theorem textualCase  :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rava» = true ∧
     (words.drop 8).take 6 = ["בשוגג", "חייב", "חטאת", "במזיד", "חייב", "סקילה"]) ∧
    (ramiPenalty true = 1 ∧ ramiPenalty false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (u : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rava» = true ∧
     (words.drop 78).take 4 = ["עד", "דעביד", "מעשה", "בגופיה"]) ∧
    (offering u false = false ∧ (offering u true = true ↔ u = true)) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.DriverBehindHisAnimal
