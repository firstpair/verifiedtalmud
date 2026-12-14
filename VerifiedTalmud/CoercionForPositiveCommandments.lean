import VerifiedTalmud.Catalog
/-! 86a:9–10. Value 1 stands for irregular treatment. It answers a man who had attributed his money to a gentile. The first flag marks a positive commandment, which for Rav Pappa includes repaying a creditor. Rav Kahana is left unnamed because of namesakes. -/
namespace Talmud.CoercionForPositiveCommandments
open Catalog

def paragraph9 : List String := ["אימא", "לי", "גופא", "דעובדא", "היכי", "הוה", "א\"ל", "תולה", "מעותיו", "בעובד", "כוכבים", "הוה", "הוא", "עשה", "שלא", "כהוגן", "לפיכך", "עשו", "בו", "שלא", "כהוגן"]
def paragraph10 : List String := ["א\"ל", "רב", "כהנא", "לרב", "פפא", "לדידך", "דאמרת", "פריעת", "בעל", "חוב", "מצוה", "אמר", "לא", "ניחא", "לי", "דאיעביד", "מצוה", "מאי", "א\"ל", "תנינא", "במה", "דברים", "אמורים", "במצות", "לא", "תעשה", "אבל", "במצות", "עשה", "כגון", "שאומרין", "לו", "עשה", "סוכה", "ואינו", "עושה", "לולב", "ואינו", "עושה"]

def words : List String := paragraph9 ++ paragraph10
abbrev response (actedImproperly : Bool) : Nat := if actedImproperly then 1 else 0
abbrev coerced (positive refuses : Bool) := positive && refuses

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 24).take 2 = ["לרב", "פפא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 12).take 9 = ["הוא", "עשה", "שלא", "כהוגן", "לפיכך", "עשו", "בו", "שלא", "כהוגן"]) ∧
    (response a = 1 ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 44).take 6 = ["במצות", "לא", "תעשה", "אבל", "במצות", "עשה"] ∧
     (words.drop 55).take 2 = ["ואינו", "עושה"]) ∧
    (coerced true r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.CoercionForPositiveCommandments
