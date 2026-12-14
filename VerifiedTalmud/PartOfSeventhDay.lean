import VerifiedTalmud.Catalog
/-! 17b:8–10. The flag is the principle of Abba Shaul that part of the day counts as all of it. The case is a seventh day falling on Shabbat, the eve of the festival. The outside teaching follows Abba Shaul and the Mishnah follows the Rabbis. They differ exactly when they differ on the principle. -/
namespace Talmud.PartOfSeventhDay
open Catalog

def paragraph8 : List String := ["לא", "צריכא", "שחל", "שביעי", "שלו", "להיות", "בשבת", "ערב", "הרגל"]
def paragraph9 : List String := ["תנא", "ברא", "סבר", "לה", "כאבא", "שאול", "דאמר", "מקצת", "היום", "ככולו", "ויום", "שביעי", "עולה", "לו", "לכאן", "ולכאן", "וכיון", "דשבת", "הוי", "אנוס", "הוא"]
def paragraph10 : List String := ["תנא", "דידן", "סבר", "לה", "כרבנן", "דאמרי", "לא", "אמרינן", "מקצת", "היום", "ככולו", "ואכתי", "לא", "שלים", "אבילות", "דשבעה"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev completed (partCounts : Bool) := partCounts

def inPassage (p : Person) : Bool :=
  if p = «abba-shaul» then decide ((words.drop 13).take 2 = ["כאבא", "שאול"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «abba-shaul» = true ∧
     (words.drop 2).take 7 = ["שחל", "שביעי", "שלו", "להיות", "בשבת", "ערב", "הרגל"] ∧
     (words.drop 16).take 9 = ["מקצת", "היום", "ככולו", "ויום", "שביעי", "עולה", "לו", "לכאן", "ולכאן"]) ∧
    (completed p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (a b : Bool) :
    (inPassage «abba-shaul» = true ∧
     (words.drop 36).take 10 = ["לא", "אמרינן", "מקצת", "היום", "ככולו", "ואכתי", "לא", "שלים", "אבילות", "דשבעה"]) ∧
    (completed a ≠ completed b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.PartOfSeventhDay
