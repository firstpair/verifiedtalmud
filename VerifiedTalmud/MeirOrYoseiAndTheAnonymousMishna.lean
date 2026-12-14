import VerifiedTalmud.Catalog
/-! 27a:19–20. The first flag marks a dispute between Rabbi Meir and Rabbi Yosei, the second an unattributed mishna that follows Rabbi Meir. Ordinarily the halakha follows Rabbi Yosei. The flags are as before. An unattributed mishna following Rabbi Meir overrides the general rule. -/
namespace Talmud.MeirOrYoseiAndTheAnonymousMishna
open Catalog

def paragraph19 : List String := ["ותיהוי", "נמי", "ר'", "יוסי", "ר\"מ", "ור'", "יוסי", "הלכה", "כר'", "יוסי"]
def paragraph20 : List String := ["שאני", "התם", "דסתם", "לן", "תנא", "כרבי", "מאיר", "והיכא", "סתם", "לן"]

def words : List String := paragraph19 ++ paragraph20
abbrev followsYosei (meirYoseiDispute anonymousMishnaForMeir : Bool) : Bool := meirYoseiDispute && !anonymousMishnaForMeir

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 0).take 4 = ["ותיהוי", "נמי", "ר'", "יוסי"]) else
  if p = «rabbi-meir» then decide ((words.drop 12).take 5 = ["דסתם", "לן", "תנא", "כרבי", "מאיר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 4 = ["ותיהוי", "נמי", "ר'", "יוסי"]) ∧
    (followsYosei true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 10).take 7 = ["שאני", "התם", "דסתם", "לן", "תנא", "כרבי", "מאיר"]) ∧
    (followsYosei d true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.MeirOrYoseiAndTheAnonymousMishna
