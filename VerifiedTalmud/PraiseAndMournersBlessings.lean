import VerifiedTalmud.Catalog
/-! 8b:7–8. The flags record a blessing of praise and a blessing addressed to the mourners, the two requests in this span. Either omitted blessing leaves the sequence incomplete. The further blessings in the passage are not modeled. -/
namespace Talmud.PraiseAndMournersBlessings
open Catalog

def paragraph7 : List String := ["אמר", "ליה", "קום", "אימא", "מלתא", "כנגד", "שבחו", "של", "הקב\"ה", "פתח", "ואמר", "האל", "הגדול", "ברוב", "גדלו", "אדיר", "וחזק", "ברוב", "נוראות", "מחיה", "מתים", "במאמרו", "עושה", "גדולות", "עד", "אין", "חקר", "ונפלאות", "עד", "אין", "מספר", "בא\"י", "מחיה", "המתים"]
def paragraph8 : List String := ["א\"ל", "קום", "אימא", "מלתא", "כנגד", "אבלים", "פתח", "ואמר", "אחינו", "המיוגעים", "המדוכאין", "באבל", "הזה", "תנו", "לבבכם", "לחקור", "את", "זאת", "זאת", "היא", "עומדת", "לעד", "נתיב", "הוא", "מששת", "ימי", "בראשית", "רבים", "שתו", "רבים", "ישתו", "כמשתה", "ראשונים", "כך", "משתה", "אחרונים", "אחינו", "בעל", "נחמות", "ינחם", "אתכם", "ברוך", "מנחם", "אבלים"]

def words : List String := paragraph7 ++ paragraph8
abbrev covered (praise mourners : Bool) := praise && mourners

theorem textualCase (a b : Bool) :
    ((words.drop 9).take 6 = ["פתח", "ואמר", "האל", "הגדול", "ברוב", "גדלו"]) ∧
    (covered a b = true ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    ((words.drop 35).take 5 = ["קום", "אימא", "מלתא", "כנגד", "אבלים"]) ∧
    (covered a b = false ↔ a = false ∨ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.PraiseAndMournersBlessings
