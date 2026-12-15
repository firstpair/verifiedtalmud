import VerifiedTalmud.Catalog
/-! 19a:1–2. The alternative assigns all its clauses to Shabbat. For a test requiring certain weekday status this rules out relying on the weekday. For the vessel already impure before the Festival, model the baraita’s caution by requiring certainty. The possibility of Festival time by itself defeats that test. -/
namespace Talmud.BeforeTheFestivalAtTwilight
open Catalog

def paragraph1 : List String := ["ואיבעית", "אימא", "רבנן", "וכולה", "מתניתין", "בשבת:"]
def paragraph2 : List String := ["תנו", "רבנן", "כלי", "שנטמא", "מערב", "יום", "טוב", "אין", "מטבילין", "אותו", "בין", "השמשות"]

def words : List String := paragraph1 ++ paragraph2
abbrev assuredWeekday (festivalPossible shabbatPossible : Bool) := !(festivalPossible || shabbatPossible)

theorem textualCase  :
    ((words.drop 0).take 6 = ["ואיבעית", "אימא", "רבנן", "וכולה", "מתניתין", "בשבת:"]) ∧
    (assuredWeekday false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    ((words.drop 8).take 10 = ["כלי", "שנטמא", "מערב", "יום", "טוב", "אין", "מטבילין", "אותו", "בין", "השמשות"]) ∧
    (assuredWeekday true s = false ∧ assuredWeekday false false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.BeforeTheFestivalAtTwilight
