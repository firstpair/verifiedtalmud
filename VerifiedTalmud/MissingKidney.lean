import VerifiedTalmud.Catalog
/-! 39a:18–20. The verse speaks of the two kidneys. The first flag marks an animal created with two kidneys and the second one that now has one. -/
namespace Talmud.MissingKidney
open Catalog

def paragraph18 : List String := ["ת\"ש", "(ויקרא", "ז,", "ד)", "ואת", "שתי", "הכליות", "ולא", "בעל", "כוליא", "אחת", "ולא", "בעל", "שלש", "כוליות", "ותניא", "אידך", "יסירנה", "לרבות", "בעל", "כוליא", "אחת"]
def paragraph19 : List String := ["סברוה", "דכ\"ע", "אין", "בריה", "באחת", "דהא", "מיחסר", "חסר", "לימא", "בהא", "קמיפלגי", "דמר", "סבר", "חסרון", "מבפנים", "שמיה", "חסרון", "ומר", "סבר", "חסרון", "מבפנים", "לא", "שמיה", "חסרון"]
def paragraph20 : List String := ["אמר", "רב", "חייא", "בר", "יוסף", "דכ\"ע", "יש", "בריה", "באחת", "וחסרון", "מבפנים", "שמיה", "חסרון", "ולא", "קשיא", "כאן", "כשנבראה", "בשתים", "וחסרו", "כאן", "כשנבראה", "באחת", "מעיקרא"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20
abbrev lacking (createdWithTwo hasOne : Bool) := createdWithTwo && hasOne

def inPassage (p : Person) : Bool :=
  if p = «rav-hiyya-b-yosef» then decide ((words.drop 48).take 3 = ["חייא", "בר", "יוסף"]) else
  false

theorem textualCase (k : Nat) :
    (inPassage «rav-hiyya-b-yosef» = true ∧
     (words.drop 7).take 8 = ["ולא", "בעל", "כוליא", "אחת", "ולא", "בעל", "שלש", "כוליות"]) ∧
    (k = 2 → k ≠ 1 ∧ k ≠ 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (c : Bool) :
    (inPassage «rav-hiyya-b-yosef» = true ∧
     (words.drop 61).take 8 = ["כאן", "כשנבראה", "בשתים", "וחסרו", "כאן", "כשנבראה", "באחת", "מעיקרא"]) ∧
    (lacking c true = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.MissingKidney
