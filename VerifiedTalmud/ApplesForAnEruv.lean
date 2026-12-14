import VerifiedTalmud.Catalog
/-! 29a:4–8. Count meals: all foods combine to make up food for two meals, and apples are food, so they qualify once two meals’ worth is present. Rava, likening himself to Ben Azzai in Tiberias, was asked how many apples. The first flag marks an explicit case, the second a general rule. Rabbi Yoḥanan: one may not learn from general rules, even one that states an exception, so the proof must come from an explicit clause. -/
namespace Talmud.ApplesForAnEruv
open Catalog

def paragraph4 : List String := ["אמר", "רבא", "הריני", "כבן", "עזאי", "בשוקי", "טבריא", "אמר", "ליה", "ההוא", "מרבנן", "לרבא", "תפוחים", "בכמה", "אמר", "ליה", "וכי", "מערבין", "בתפוחים"]
def paragraph5 : List String := ["ולא", "והתנן", "כל", "האוכלין", "מצטרפין", "לפסול", "את", "הגוויה", "בחצי", "פרס", "ובמזון", "שתי", "סעודות", "לעירוב", "וכביצה", "לטמא", "טומאת", "אוכלים"]
def paragraph6 : List String := ["והאי", "מאי", "תיובתא", "אילימא", "משום", "דקתני", "כל", "האוכלין", "והני", "בני", "אכילה", "נינהו", "והאמר", "רבי", "יוחנן", "אין", "למדין", "מן", "הכללות", "ואפילו", "במקום", "שנאמר", "בו", "חוץ"]
def paragraph7 : List String := ["אלא", "משום", "דקתני", "ובמזון", "שתי", "סעודות", "לעירוב", "וכביצה", "לטמא", "טומאת", "אוכלין", "והני", "נמי", "בני", "טמויי", "טומאת", "אוכלין", "נינהו"]
def paragraph8 : List String := ["וכמה", "אמר", "ר\"נ", "תפוחים", "בקב"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
abbrev eruvSuffices (meals : Nat) : Bool := decide (meals ≥ 2)
abbrev canLearn (explicitCase generalRule : Bool) := explicitCase && !generalRule

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["אמר", "רבא", "הריני"]) else
  if p = «shimon-b-azzai» then decide ((words.drop 3).take 2 = ["כבן", "עזאי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 49).take 3 = ["והאמר", "רבי", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «shimon-b-azzai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 29).take 4 = ["ובמזון", "שתי", "סעודות", "לעירוב"]) ∧
    (eruvSuffices 2 = true ∧ eruvSuffices 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    (inPassage «rava» = true ∧
     inPassage «shimon-b-azzai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 52).take 9 = ["אין", "למדין", "מן", "הכללות", "ואפילו", "במקום", "שנאמר", "בו", "חוץ"]) ∧
    (canLearn true false = true ∧ canLearn e true = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.ApplesForAnEruv
