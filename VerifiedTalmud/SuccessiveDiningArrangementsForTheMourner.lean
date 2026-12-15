import VerifiedTalmud.Catalog
/-! 17b:16–17. Rank the four listed arrangements from another room through turning away. Use the first available option. Treat the possibility of making a partition separately from both alternative locations. -/
namespace Talmud.SuccessiveDiningArrangementsForTheMourner
open Catalog

def paragraph16 : List String := ["גמ׳", "מוטל", "לפניו", "אין", "ושאינו", "מוטל", "לפניו", "לא"]
def paragraph17 : List String := ["ורמינהי", "מי", "שמתו", "מוטל", "לפניו", "אוכל", "בבית", "אחר", "ואם", "אין", "לו", "בית", "אחר", "אוכל", "בבית", "חבירו", "ואם", "אין", "לו", "בית", "חבירו", "עושה", "מחיצה", "ואוכל", "ואם", "אין", "לו", "דבר", "לעשות", "מחיצה", "מחזיר", "פניו", "ואוכל", "ואינו", "מיסב", "ואוכל", "ואינו", "אוכל", "בשר", "ואינו", "שותה", "יין", "ואינו", "מברך", "ואינו", "מזמן"]

def words : List String := paragraph16 ++ paragraph17
abbrev place (other friend partition : Bool) : Nat := if other then 1 else if friend then 2 else if partition then 3 else 4

theorem textualCase (a f p : Bool) :
    ((words.drop 13).take 11 = ["אוכל", "בבית", "אחר", "ואם", "אין", "לו", "בית", "אחר", "אוכל", "בבית", "חבירו"]) ∧
    (place a f p = 2 ↔ a = false ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases f <;> cases p <;> decide

theorem consequence (a f p : Bool) :
    ((words.drop 29).take 12 = ["עושה", "מחיצה", "ואוכל", "ואם", "אין", "לו", "דבר", "לעשות", "מחיצה", "מחזיר", "פניו", "ואוכל"]) ∧
    (place a f p = 4 ↔ a = false ∧ f = false ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases f <;> cases p <;> decide

end Talmud.SuccessiveDiningArrangementsForTheMourner
