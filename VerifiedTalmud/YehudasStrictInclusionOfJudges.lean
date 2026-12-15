import VerifiedTalmud.Catalog
/-! 49b:12–14. Represent eligibility in the two classes of cases separately. The implication runs from capital to monetary cases. Use Yehuda’s monetary-only example. The final reply assigns different illustrative cases to the two teachings. -/
namespace Talmud.YehudasStrictInclusionOfJudges
open Catalog

def paragraph12 : List String := ["מתני׳", "כל", "הראוי", "לדון", "דיני", "נפשות", "ראוי", "לדון", "דיני", "ממונות", "ויש", "שראוי", "לדון", "דיני", "ממונות", "ואינו", "ראוי", "לדון", "דיני", "נפשות"]
def paragraph13 : List String := ["גמ׳", "אמר", "רב", "יהודה", "לאתויי", "ממזר"]
def paragraph14 : List String := ["תנינא", "חדא", "זימנא", "הכל", "כשרין", "לדון", "דיני", "ממונות", "ואין", "הכל", "כשרין", "לדון", "דיני", "נפשות", "והוינן", "בה", "לאתויי", "מאי", "ואמר", "רב", "יהודה", "לאתויי", "ממזר", "חדא", "לאתויי", "גר", "וחדא", "לאתויי", "ממזר"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev reporter := «rav-yehudah-b-yechezkel»
abbrev eligible (capital monetary : Bool) := capital → monetary

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 22).take 2 = ["רב", "יהודה"]) else
  false

theorem textualCase (c m : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 1).take 9 = ["כל", "הראוי", "לדון", "דיני", "נפשות", "ראוי", "לדון", "דיני", "ממונות"]) ∧
    (reporter = «rav-yehudah-b-yechezkel» ∧ (¬ eligible c m ↔ c = true ∧ m = false)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases m <;> decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 21).take 5 = ["אמר", "רב", "יהודה", "לאתויי", "ממזר"] ∧
     (words.drop 49).take 6 = ["חדא", "לאתויי", "גר", "וחדא", "לאתויי", "ממזר"]) ∧
    (eligible false true ∧ ¬ eligible true false ∧ words.count "ממזר" = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YehudasStrictInclusionOfJudges
