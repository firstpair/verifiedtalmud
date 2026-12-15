import VerifiedTalmud.Catalog
/-! 71a:2–4. The first flag says the night is the last night of the Festival, the second that days of rejoicing preceded it. The last night is included. The baraita’s own reason: the last night has rejoicing before it, the first night does not. -/
namespace Talmud.RejoicingOnTheLastFestivalNight
open Catalog

def paragraph2 : List String := ["לימא", "מסייע", "ליה", "(דברים", "טז,", "טו)", "והיית", "אך", "שמח", "לרבות", "לילי", "י\"ט", "האחרון", "לשמחה", "אתה", "אומר", "לילי", "י\"ט", "האחרון", "או", "אינו", "אלא", "לילי", "יום", "טוב", "הראשון", "תלמוד", "לומר", "אך", "(שמח)", "חלק"]
def paragraph3 : List String := ["מ\"ט", "לאו", "משום", "דאין", "לו", "במה", "ישמח"]
def paragraph4 : List String := ["לא", "כדתני", "טעמא", "מה", "ראית", "לרבות", "לילי", "יום", "טוב", "האחרון", "ולהוציא", "לילי", "יום", "טוב", "ראשון", "מרבה", "אני", "לילי", "יום", "טוב", "האחרון", "שיש", "שמחה", "לפניו", "ומוציא", "אני", "לילי", "יום", "טוב", "ראשון", "שאין", "שמחה", "לפניו"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev included (isLast joyBefore : Bool) : Bool := joyBefore && (isLast || joyBefore)

theorem textualCase (l : Bool) :
    ((words.drop 9).take 5 = ["לרבות", "לילי", "י\"ט", "האחרון", "לשמחה"]) ∧
    (included l true = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (l : Bool) :
    ((words.drop 62).take 9 = ["ומוציא", "אני", "לילי", "יום", "טוב", "ראשון", "שאין", "שמחה", "לפניו"]) ∧
    (included l false = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.RejoicingOnTheLastFestivalNight
