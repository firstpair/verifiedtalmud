import VerifiedTalmud.Catalog
/-! 64a:6–9. Track a proposed proof requiring juxtaposed terms with distinct meanings and a document still held. The first reply denies juxtaposition. Even granting the terminology argument, the torn document is no longer under the agent’s control. This tests only the suggested reliance on possession. -/
namespace Talmud.SeparateTeachingsAndPossessionOfTheWrit
open Catalog

def paragraph6 : List String := ["והא", "תניא", "וכן", "לגיטין", "גיטי", "ממון", "והתניא", "וכן", "לשטרות"]
def paragraph7 : List String := ["מידי", "גבי", "הדדי", "תניא"]
def paragraph8 : List String := ["תנן", "האשה", "שאמרה", "התקבל", "לי", "גיטי", "צריכה", "שתי", "כיתי", "עדים", "שנים", "שיאמרו", "בפנינו", "אמרה", "ושנים", "שיאמרו", "בפנינו", "קבל", "וקרע", "ואמאי", "ליהמניה", "לשליש"]
def paragraph9 : List String := ["מי", "קא", "נפיק", "גיטא", "מתותי", "ידיה", "דליהמניה"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
abbrev proof1935 (together distinct held : Bool) := together && distinct && held

theorem textualCase (d h : Bool) :
    ((words.drop 6).take 3 = ["והתניא", "וכן", "לשטרות"] ∧
     (words.drop 9).take 4 = ["מידי", "גבי", "הדדי", "תניא"]) ∧
    (proof1935 true d h ≠ proof1935 false d h ↔ d = true ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases h <;> decide

theorem consequence (j d h : Bool) :
    ((words.drop 29).take 3 = ["בפנינו", "קבל", "וקרע"] ∧
     (words.drop 35).take 7 = ["מי", "קא", "נפיק", "גיטא", "מתותי", "ידיה", "דליהמניה"]) ∧
    (proof1935 j d true = true ∧ proof1935 j d h = false ↔ j = true ∧ d = true ∧ h = false) := by
  refine ⟨by decide, ?_⟩
  cases j <;> cases d <;> cases h <;> decide

end Talmud.SeparateTeachingsAndPossessionOfTheWrit
