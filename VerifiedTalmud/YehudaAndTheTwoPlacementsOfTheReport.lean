import VerifiedTalmud.Catalog
/-! 28a:16–17. Search for the complete chain from Rav Yehuda to Shmuel in each paragraph. Despite the change in the clause being discussed it occurs exactly once in each account. The next three words in both placements are identical. This isolates the common restrictive introduction before the interpretations diverge. -/
namespace Talmud.YehudaAndTheTwoPlacementsOfTheReport
open Catalog

def paragraph16 : List String := ["איכא", "דמתני", "לה", "אמתניתין", "אין", "משחיזין", "את", "הסכין", "ביו\"ט", "אמר", "רב", "יהודה", "אמר", "שמואל", "לא", "שנו", "אלא", "לחדדה", "אבל", "להעביר", "שמנוניתה", "מותר", "מכלל", "דע\"ג", "חברתה", "אפילו", "לחדדה", "נמי", "מותר"]
def paragraph17 : List String := ["ואיכא", "דמתני", "לה", "אסיפא", "אבל", "משיאה", "על", "גבי", "חברתה", "אמר", "רב", "יהודה", "אמר", "שמואל", "לא", "שנו", "אלא", "להעביר", "שמנוניתה", "אבל", "לחדדה", "אסור", "מכלל", "דבמשחזת", "אפילו", "להעביר", "שמנוניתה", "אסור"]

def words : List String := paragraph16 ++ paragraph17
def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def chain := ["אמר","רב","יהודה","אמר","שמואל"].map String.toList
def offset (l : List String) := (List.range l.length).filter (fun i => ((l.drop i).take 5).map letters == chain)

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 10).take 2 = ["רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 13).take 1 = ["שמואל"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 4 = ["איכא", "דמתני", "לה", "אמתניתין"] ∧
     (words.drop 29).take 4 = ["ואיכא", "דמתני", "לה", "אסיפא"] ∧
     (words.drop 9).take 5 = ["אמר", "רב", "יהודה", "אמר", "שמואל"]) ∧
    ((offset paragraph16).length = 1 ∧ (offset paragraph17).length = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 14).take 3 = ["לא", "שנו", "אלא"] ∧
     (words.drop 51).take 2 = ["מכלל", "דבמשחזת"] ∧
     (words.drop 9).take 5 = ["אמר", "רב", "יהודה", "אמר", "שמואל"]) ∧
    ([paragraph16,paragraph17].map (fun l => ((l.drop ((offset l).headD 0 + 5)).take 3).map letters) = List.replicate 2 (["לא","שנו","אלא"].map String.toList)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YehudaAndTheTwoPlacementsOfTheReport
