import VerifiedTalmud.Catalog
/-! 45b:16–17. A true flag means the water acquired a Sabbath residence in the ocean before falling. That is the objection raised here. On Rabbi Eliezer’s view cited here all water comes from the ocean. The model compares only this one feature. -/
namespace Talmud.OceanWaterResidence
open Catalog

def paragraph16 : List String := ["אמר", "מר", "ביום", "טוב", "הרי", "הן", "כרגלי", "כל", "אדם", "ואמאי", "ליקני", "שביתה", "באוקיינוס"]
def paragraph17 : List String := ["לימא", "דלא", "כרבי", "אליעזר", "דאי", "כר'", "אליעזר", "הא", "אמר", "כל", "העולם", "כולו", "ממי", "אוקיינוס", "הוא", "שותה"]

def words : List String := paragraph16 ++ paragraph17
abbrev likeEveryone (restedAtOcean : Bool) := !restedAtOcean

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 16).take 1 = ["אליעזר"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 2).take 7 = ["ביום", "טוב", "הרי", "הן", "כרגלי", "כל", "אדם"] ∧
     (words.drop 10).take 3 = ["ליקני", "שביתה", "באוקיינוס"]) ∧
    (likeEveryone r = true ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 22).take 7 = ["כל", "העולם", "כולו", "ממי", "אוקיינוס", "הוא", "שותה"]) ∧
    (likeEveryone a = likeEveryone b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.OceanWaterResidence
