import VerifiedTalmud.Catalog
/-! 53b:6–7. Rava said the power of the walls to absorb is rabbinic, and one might limit it to standing walls. The answer is that the Sages did not distinguish. Only produce worth less than a peruta. The teaching says the walls hold that too. -/
namespace Talmud.PartitionsThatAbsorbTithe
open Catalog

def paragraph6 : List String := ["ונפרקיה", "האמר", "רבא", "מחיצה", "לאכול", "דאורייתא", "מחיצה", "לקלוט", "דרבנן", "וכי", "גזרו", "רבנן", "כי", "איתנהו", "למחיצות", "כי", "ליתנהו", "למחיצות", "לא", "גזרו", "רבנן", "לא", "פלוג", "רבנן"]
def paragraph7 : List String := ["אי", "הכי", "מאי", "איריא", "אין", "בו", "שוה", "פרוטה", "אפילו", "יש", "בו", "נמי", "לא", "מיבעיא", "קאמר", "לא", "מיבעיא", "יש", "בו", "דקלטן", "ליה", "מחיצות", "אבל", "אין", "בו", "אימא", "לא", "קלטו", "ליה", "מחיצות", "קא", "משמע", "לן"]

def words : List String := paragraph6 ++ paragraph7
abbrev absorbed (wallsStand sagesDistinguish : Bool) := wallsStand || !sagesDistinguish
abbrev heldByWalls (worthAPeruta ruleCoversLess : Bool) := worthAPeruta || ruleCoversLess

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 3 = ["האמר", "רבא", "מחיצה"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 21).take 3 = ["לא", "פלוג", "רבנן"]) ∧
    (absorbed false d = true ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (w r : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 46).take 11 = ["אבל", "אין", "בו", "אימא", "לא", "קלטו", "ליה", "מחיצות", "קא", "משמע", "לן"]) ∧
    (heldByWalls w r = false ↔ w = false ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases r <;> decide

end Talmud.PartitionsThatAbsorbTithe
