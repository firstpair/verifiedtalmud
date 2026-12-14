import VerifiedTalmud.Catalog
/-! 19b:12–13. For the case cited in the objection, five is exactly the remaining portion of seven if the festival supplies no credit. Compare the alternatives in Abaye’s question for a burial during the festival. The difference is capped at thirty, independently of the seven-day calculation. -/
namespace Talmud.AbayeFestivalCounting
open Catalog

def paragraph12 : List String := ["בעא", "מיניה", "אביי", "(מרבא)", "קברו", "ברגל", "רגל", "עולה", "לו", "למנין", "שלשים", "או", "אין", "רגל", "עולה", "לו", "למנין", "שלשים", "למנין", "שבעה", "לא", "קמיבעיא", "לי", "דלא", "נהגא", "מצות", "שבעה", "ברגל", "כי", "קא", "מיבעיא", "לי", "למנין", "שלשים", "דקא", "נהגא", "מצות", "שלשים", "ברגל", "מאי"]
def paragraph13 : List String := ["א\"ל", "אינו", "עולה", "איתיביה", "הקובר", "את", "מתו", "שני", "ימים", "קודם", "הרגל", "מונה", "חמשה", "ימים", "אחר", "הרגל", "ומלאכתו", "נעשית", "ע\"י", "אחרים", "ועבדיו", "ושפחותיו", "עושים", "בצינעא", "בתוך", "ביתו", "ואין", "רבים", "מתעסקין", "עמו"]

def words : List String := paragraph12 ++ paragraph13
def remainingDays (target credited : Nat) := target - credited

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 2).take 1 = ["אביי"]) else
  false

theorem textualCase (k : Nat) :
    (inPassage «abaye» = true ∧
     (words.drop 47).take 9 = ["שני", "ימים", "קודם", "הרגל", "מונה", "חמשה", "ימים", "אחר", "הרגל"]) ∧
    (remainingDays 7 (2+k) = 5 ↔ k = 0) := by
  refine ⟨by decide, ?_⟩
  unfold remainingDays
  omega

theorem consequence (f : Nat) :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 3 = ["בעא", "מיניה", "אביי"] ∧
     (words.drop 6).take 12 = ["רגל", "עולה", "לו", "למנין", "שלשים", "או", "אין", "רגל", "עולה", "לו", "למנין", "שלשים"]) ∧
    (remainingDays 30 0 - remainingDays 30 f = min f 30) := by
  refine ⟨by decide, ?_⟩
  unfold remainingDays
  omega

end Talmud.AbayeFestivalCounting
