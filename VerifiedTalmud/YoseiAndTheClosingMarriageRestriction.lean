import VerifiedTalmud.Catalog
/-! 43b:5–6. Model the early permission alone. The suggested reinterpretation permits marriage for those divorced from betrothal. The literal wording instead mentions betrothal. Neither flag describes the end of the waiting period. Compare with the inference that before three months betrothal is allowed while marriage is withheld. Only the literal reading supplies that pair for every prior status. -/
namespace Talmud.YoseiAndTheClosingMarriageRestriction
open Catalog

def paragraph5 : List String := ["האי", "מאי", "קושיא", "אילימא", "דקתני", "רבי", "יוסי", "אומר", "כל", "הנשים", "יתארסו", "מי", "אלימא", "ממתני'", "דאוקימנא", "בארוסות", "גרושות", "ינשאו", "ה\"נ", "כל", "ארוסות", "גרושות", "ינשאו"]
def paragraph6 : List String := ["אלא", "מסיפא", "דקתני", "וכולן", "לא", "ינשאו", "עד", "שיהו", "להן", "ג'", "חדשים", "אינסובי", "הוא", "דלא", "הא", "איתרוסי", "שפיר", "דמי"]

def words : List String := paragraph5 ++ paragraph6
abbrev reading1415 (narrow newlyBetrothed divorcedFromBetrothal : Bool) := if narrow then !newlyBetrothed && divorcedFromBetrothal else newlyBetrothed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 5).take 2 = ["רבי", "יוסי"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 3).take 8 = ["אילימא", "דקתני", "רבי", "יוסי", "אומר", "כל", "הנשים", "יתארסו"] ∧
     (words.drop 18).take 5 = ["ה\"נ", "כל", "ארוסות", "גרושות", "ינשאו"]) ∧
    (reading1415 true false d ≠ reading1415 false false d ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (n d : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 26).take 8 = ["וכולן", "לא", "ינשאו", "עד", "שיהו", "להן", "ג'", "חדשים"] ∧
     (words.drop 34).take 7 = ["אינסובי", "הוא", "דלא", "הא", "איתרוסי", "שפיר", "דמי"]) ∧
    ((reading1415 n true d = true ∧ reading1415 n false d = false) ↔ n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases d <;> decide

end Talmud.YoseiAndTheClosingMarriageRestriction
