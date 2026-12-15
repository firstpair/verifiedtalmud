import VerifiedTalmud.Catalog
/-! 16a:17–19. The two cases are ignorance of the day and ignorance of the labor category. The latter raises the distinct bodies analogy. Treat the second reading as asking about intervening days. Compare the questions without supplying an answer. -/
namespace Talmud.WhichSabbathQuestionRemainsOpen
open Catalog

def paragraph17 : List String := ["ושבתות", "היכי", "מיבעי", "ליה", "שגגת", "שבת", "וזדון", "מלאכות", "פשיטא", "ליה", "דימים", "שבינתיים", "הויין", "ידיעה", "לחלק"]
def paragraph18 : List String := ["וזדון", "שבת", "ושגגת", "מלאכות", "הוא", "דבעי", "מיניה", "אי", "כגופין", "דמיין", "אי", "לא"]
def paragraph19 : List String := ["או", "דלמא", "זדון", "שבת", "ושגגת", "מלאכות", "פשיטא", "ליה", "דכגופין", "דמיין", "ושגגת", "שבת", "וזדון", "מלאכות", "הוא", "דבעי", "מיניה", "דימים", "שבינתים", "אי", "הויין", "ידיעה", "לחלק", "אי", "לא"]

def words : List String := paragraph17 ++ paragraph18 ++ paragraph19
abbrev openIssue (secondReading unawareOfDay : Bool) := secondReading == unawareOfDay

theorem textualCase (d : Bool) :
    ((words.drop 8).take 7 = ["פשיטא", "ליה", "דימים", "שבינתיים", "הויין", "ידיעה", "לחלק"] ∧
     (words.drop 22).take 5 = ["אי", "כגופין", "דמיין", "אי", "לא"]) ∧
    (openIssue false d = true ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    ((words.drop 27).take 8 = ["או", "דלמא", "זדון", "שבת", "ושגגת", "מלאכות", "פשיטא", "ליה"] ∧
     (words.drop 44).take 8 = ["דימים", "שבינתים", "אי", "הויין", "ידיעה", "לחלק", "אי", "לא"]) ∧
    (openIssue true d = !openIssue false d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.WhichSabbathQuestionRemainsOpen
