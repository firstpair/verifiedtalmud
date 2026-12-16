import VerifiedTalmud.Catalog
/-! 38b:5–6. Where the priest never ascends, failure to ascend raises a question about lineage without establishing disqualification. The concern on a missed occasion applies only if the priest does not ascend even occasionally. -/
namespace Talmud.OccasionalPriestlyAscent
open Catalog

def paragraph5 : List String := ["רב", "אמר", "חוששין", "שמא", "בן", "גרושה", "או", "בן", "חלוצה", "הוא"]
def paragraph6 : List String := ["ולא", "פליגי", "הא", "דסליק", "לפרקים", "הא", "דלא", "סליק", "לפרקים"]

def words : List String := paragraph5 ++ paragraph6
abbrev concern175 (missed occasional : Bool) := missed && !occasional

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 1 = ["רב"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 0).take 10 = ["רב", "אמר", "חוששין", "שמא", "בן", "גרושה", "או", "בן", "חלוצה", "הוא"]) ∧
    (concern175 m false = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (o : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 10).take 9 = ["ולא", "פליגי", "הא", "דסליק", "לפרקים", "הא", "דלא", "סליק", "לפרקים"]) ∧
    (concern175 true o = true ↔ o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.OccasionalPriestlyAscent
