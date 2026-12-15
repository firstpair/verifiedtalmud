import VerifiedTalmud.Catalog
/-! 35b:18–19. In the alternate report, assume the child was nonviable. Reish Lakish discounts the earlier act during pregnancy. His reply reads the wording as a contrast to the first clause and accepts the earlier act. Divorce remains an option. -/
namespace Talmud.MaintainHerInTheAlternateReport
open Catalog

def paragraph18 : List String := ["איכא", "דאמרי", "איתיביה", "ר\"ל", "לרבי", "יוחנן", "אין", "הולד", "של", "קיימא", "יקיים", "בשלמא", "לדידי", "דאמינא", "חליצת", "מעוברת", "לא", "שמה", "חליצה", "וביאת", "מעוברת", "לא", "שמה", "ביאה", "היינו", "דקתני", "יקיים", "יחזור", "ויבעול", "ויקיים", "דלא", "סגי", "בלאו", "הכי"]
def paragraph19 : List String := ["אלא", "לדידך", "רצה", "יוציא", "רצה", "יקיים", "מיבעי", "ליה", "אה\"נ", "איידי", "דתנא", "רישא", "יוציא", "תנא", "נמי", "סיפא", "יקיים"]

def words : List String := paragraph18 ++ paragraph19
abbrev completed (acceptEarlier repeatAct : Bool) := acceptEarlier || repeatAct

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 3).take 1 = ["ר\"ל"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 4).take 2 = ["לרבי", "יוחנן"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 6).take 5 = ["אין", "הולד", "של", "קיימא", "יקיים"] ∧
     (words.drop 19).take 5 = ["וביאת", "מעוברת", "לא", "שמה", "ביאה"] ∧
     (words.drop 27).take 3 = ["יחזור", "ויבעול", "ויקיים"]) ∧
    (completed false r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 36).take 4 = ["רצה", "יוציא", "רצה", "יקיים"] ∧
     (words.drop 43).take 8 = ["איידי", "דתנא", "רישא", "יוציא", "תנא", "נמי", "סיפא", "יקיים"]) ∧
    (completed true r ≠ completed false r ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.MaintainHerInTheAlternateReport
