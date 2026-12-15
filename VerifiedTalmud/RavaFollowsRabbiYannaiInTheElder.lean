import VerifiedTalmud.Catalog
/-! 83b:4–5. The objection that the priesthood prohibition is different fails if Rabbi Eliezer’s source is the priesthood prohibition; flags: Rava follows Rabbi Yannai, the source is the priesthood. Rava taught following Rabbi Yannai in the name of an elder, who derives Rabbi Eliezer’s view from another source, so the refutation stands. -/
namespace Talmud.RavaFollowsRabbiYannaiInTheElder
open Catalog

def paragraph4 : List String := ["ומאי", "פירכא", "אי", "נימא", "איסור", "כהונה", "שאני", "הא", "ר\"א", "נמי", "מאיסור", "כהונה", "קא", "מייתי", "ליה"]
def paragraph5 : List String := ["רבא", "כרבי", "ינאי", "משום", "זקן", "אחד", "קא", "מתני:"]

def words : List String := paragraph4 ++ paragraph5
abbrev refutationStands (followsYannai derivesFromPriesthood : Bool) : Bool := followsYannai && !derivesFromPriesthood

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 15).take 1 = ["רבא"]) else
  if p = «rabbi-yannai» then decide ((words.drop 17).take 1 = ["ינאי"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 0).take 7 = ["ומאי", "פירכא", "אי", "נימא", "איסור", "כהונה", "שאני"]) ∧
    (refutationStands false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 15).take 6 = ["רבא", "כרבי", "ינאי", "משום", "זקן", "אחד"]) ∧
    (refutationStands true false = true ∧ refutationStands true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavaFollowsRabbiYannaiInTheElder
