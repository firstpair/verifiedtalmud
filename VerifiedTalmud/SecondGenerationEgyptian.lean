import VerifiedTalmud.Catalog
/-! 69a:12–13. The flags mark Rabbi Yosei’s view, a man whose offspring are unfit, and a forbidden union. On his view only the status of the offspring decides. A second-generation Egyptian or Edomite is forbidden to her, but his children may enter the assembly. The first tanna disqualifies her through the forbidden union; Rabbi Yosei does not. -/
namespace Talmud.SecondGenerationEgyptian
open Catalog

def paragraph12 : List String := ["ורבי", "יוסי", "אומר", "כל", "שזרעו", "פסול", "פוסל", "וכל", "שאין", "זרעו", "פסול", "אינו", "פוסל", "מאי", "איכא", "בין", "ת\"ק", "לרבי", "יוסי"]
def paragraph13 : List String := ["אמר", "ר'", "יוחנן", "מצרי", "שני", "ואדומי", "שני", "איכא", "בינייהו"]

def words : List String := paragraph12 ++ paragraph13
abbrev disqualifies (followsYosei offspringUnfit forbiddenUnion : Bool) := if followsYosei then offspringUnfit else forbiddenUnion

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 0).take 2 = ["ורבי", "יוסי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 20).take 2 = ["ר'", "יוחנן"]) else
  false

theorem textualCase (o f : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 3).take 10 = ["כל", "שזרעו", "פסול", "פוסל", "וכל", "שאין", "זרעו", "פסול", "אינו", "פוסל"]) ∧
    (disqualifies true o f = o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases f <;> decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 22).take 6 = ["מצרי", "שני", "ואדומי", "שני", "איכא", "בינייהו"]) ∧
    (disqualifies y false true = !y) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.SecondGenerationEgyptian
