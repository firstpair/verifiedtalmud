import VerifiedTalmud.Catalog
/-! 26b:9–10. The first flag marks study for its own sake, the second worry. Ulla says worry is effective even against words of Torah. The flags are as before. Rabba says that if they study for its own sake, worry does not prevail. Plain Rabba is taken to be Rabba bar Naḥmani. -/
namespace Talmud.WorryAndTorahForItsSake
open Catalog

def paragraph9 : List String := ["אמר", "עולא", "מחשבה", "מועלת", "אפילו", "לד\"ת", "שנאמר", "(איוב", "ה,", "יב)", "מפר", "מחשבות", "ערומים", "ולא", "תעשינה", "ידיהם", "תושיה"]
def paragraph10 : List String := ["אמר", "רבה", "אם", "עסוקין", "לשמה", "אינה", "מועלת", "שנאמר", "(משלי", "יט,", "כא)", "רבות", "מחשבות", "בלב", "איש", "ועצת", "ה'", "היא", "תקום", "עצה", "שיש", "בה", "דבר", "ה'", "היא", "תקום", "לעולם:"]

def words : List String := paragraph9 ++ paragraph10
abbrev worryDisturbs (forItsOwnSake worried : Bool) : Bool := worried && !forItsOwnSake

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 0).take 2 = ["אמר", "עולא"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 17).take 2 = ["אמר", "רבה"]) else
  false

theorem textualCase  :
    (inPassage «ulla» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 2).take 4 = ["מחשבה", "מועלת", "אפילו", "לד\"ת"]) ∧
    (worryDisturbs false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 19).take 5 = ["אם", "עסוקין", "לשמה", "אינה", "מועלת"]) ∧
    (worryDisturbs true w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.WorryAndTorahForItsSake
