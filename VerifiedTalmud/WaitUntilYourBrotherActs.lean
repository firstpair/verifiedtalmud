import VerifiedTalmud.Catalog
/-! 41a:3–4. Wait until your brother performs ḥalitza or levirate marriage. The flags mark that act and the yevama’s death. The ruling is given in the name of Rabbi Yehuda ben Beteira, whom the catalog cannot settle between its two entries, so he is left unnamed. Then too he may marry his betrothed, as he may once his brother has acted. -/
namespace Talmud.WaitUntilYourBrotherActs
open Catalog

def paragraph3 : List String := ["שומרת", "יבם", "שקידש", "אחיו", "את", "אחותה", "משום", "רבי", "יהודה", "בן", "בתירא", "אמרו", "אומרים", "לו", "המתן", "עד", "שיעשה", "אחיך", "מעשה"]
def paragraph4 : List String := ["חלץ", "לה", "אחיו", "או", "כנסה", "יכנוס", "את", "אשתו", "מתה", "היבמה", "יכנוס", "את", "אשתו", "מת", "יבם", "יוציא", "את", "אשתו", "בגט", "ואשת", "אחיו", "בחליצה:"]

def words : List String := paragraph3 ++ paragraph4
abbrev mayMarryWife (brotherActed yevamaDied : Bool) : Bool := brotherActed || yevamaDied

theorem textualCase (d : Bool) :
    ((words.drop 12).take 7 = ["אומרים", "לו", "המתן", "עד", "שיעשה", "אחיך", "מעשה"]) ∧
    (mayMarryWife false false = false ∧ mayMarryWife true d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (b : Bool) :
    ((words.drop 27).take 5 = ["מתה", "היבמה", "יכנוס", "את", "אשתו"]) ∧
    (mayMarryWife b true = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.WaitUntilYourBrotherActs
