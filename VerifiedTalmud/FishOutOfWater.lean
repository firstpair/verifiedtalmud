import VerifiedTalmud.Catalog
/-! 3b:16–17. The flag records that they remain in the sea. People are compared to them for leaving Torah and commandments. The flag marks cold and snares. -/
namespace Talmud.FishOutOfWater
open Catalog

def paragraph16 : List String := ["אמר", "רב", "יהודה", "אמר", "שמואל", "מאי", "דכתיב", "(חבקוק", "א,", "יד)", "ותעשה", "אדם", "כדגי", "הים", "כרמש", "לא", "מושל", "בו", "למה", "נמשלו", "בני", "אדם", "כדגי", "הים", "לומר", "לך", "מה", "דגים", "שבים", "כיון", "שעולין", "ליבשה", "מיד", "מתים", "אף", "בני", "אדם", "כיון", "שפורשין", "מדברי", "תורה", "ומן", "המצות", "מיד", "מתים", "דבר", "אחר", "מה", "דגים", "שבים", "כיון", "שקדרה", "עליהם", "חמה", "מיד", "מתים", "כך", "בני", "אדם", "כיון", "שקדרה", "עליהם", "חמה", "מיד", "מתים"]
def paragraph17 : List String := ["איבעית", "אימא", "בעולם", "הזה", "ואיבעית", "אימא", "לעולם", "הבא", "איבעית", "אימא", "בעולם", "הזה", "כדר'", "חנינא", "דא\"ר", "חנינא", "הכל", "בידי", "שמים", "חוץ", "מצנים", "פחים", "שנאמר", "(משלי", "כב,", "ה)", "צנים", "פחים", "בדרך", "עקש", "שומר", "נפשו", "ירחק", "מהם"]

def words : List String := paragraph16 ++ paragraph17
abbrev alive (inElement : Bool) := inElement
abbrev heavenDecides (coldOrTraps : Bool) := !coldOrTraps

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 2).take 1 = ["יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 4).take 1 = ["שמואל"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 78).take 1 = ["חנינא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 26).take 8 = ["מה", "דגים", "שבים", "כיון", "שעולין", "ליבשה", "מיד", "מתים"]) ∧
    (alive s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 81).take 6 = ["הכל", "בידי", "שמים", "חוץ", "מצנים", "פחים"]) ∧
    (heavenDecides c = false ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.FishOutOfWater
