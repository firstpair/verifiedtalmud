import VerifiedTalmud.Catalog
/-! 36a:16–17. Two parts receive the blessing for produce of the ground and two the blessing for fruit of the tree. A true flag means people plant the tree with that part in mind. -/
namespace Talmud.CaperBlessings
open Catalog

def paragraph16 : List String := ["וכל", "היכא", "דלא", "נטעי", "אינשי", "אדעתא", "דהכי", "לא", "מברכינן", "עליה", "והרי", "צלף", "דנטעי", "אינשי", "אדעתא", "דפרחא", "ותנן", "על", "מיני", "נצפה", "על", "העלין", "ועל", "התמרות", "אומר", "בורא", "פרי", "האדמה", "ועל", "האביונות", "ועל", "הקפריסין", "אומר", "בורא", "פרי", "העץ"]
def paragraph17 : List String := ["אמר", "רב", "נחמן", "בר", "יצחק", "צלף", "נטעי", "אינשי", "אדעתא", "דשותא", "דקלא", "לא", "נטעי", "אינשי", "אדעתא", "דקורא", "ואע\"ג", "דקלסיה", "שמואל", "לרב", "יהודה", "הלכתא", "כותיה", "דשמואל:"]

def words : List String := paragraph16 ++ paragraph17
abbrev treeBlessing (plantedForIt : Bool) := plantedForIt

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 38).take 3 = ["נחמן", "בר", "יצחק"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 53).take 2 = ["דקלסיה", "שמואל"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 55).take 2 = ["לרב", "יהודה"]) else
  false

theorem textualCase (g t : Nat) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 20).take 16 = ["על", "העלין", "ועל", "התמרות", "אומר", "בורא", "פרי", "האדמה", "ועל", "האביונות", "ועל", "הקפריסין", "אומר", "בורא", "פרי", "העץ"]) ∧
    (g = 2 → t = 2 → g + t = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 41).take 11 = ["צלף", "נטעי", "אינשי", "אדעתא", "דשותא", "דקלא", "לא", "נטעי", "אינשי", "אדעתא", "דקורא"]) ∧
    (treeBlessing a ≠ treeBlessing b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.CaperBlessings
