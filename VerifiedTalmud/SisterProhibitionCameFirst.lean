import VerifiedTalmud.Catalog
/-! 13b:10–11. A prohibition does not take effect where another already stands. The numbers give the order of the marriages. When the living brother married first, the prohibition of a wife’s sister came first. -/
namespace Talmud.SisterProhibitionCameFirst
open Catalog

def paragraph10 : List String := ["רבא", "אמר", "טעמייהו", "דבית", "שמאי", "דאין", "איסור", "חל", "על", "איסור"]
def paragraph11 : List String := ["תינח", "היכא", "דנשא", "מת", "ואחר", "כך", "נשא", "חי", "לא", "אתי", "איסור", "אחות", "אשה", "וחייל", "אאיסור", "אשת", "אח", "אלא", "נשא", "חי", "ואחר", "כך", "נשא", "מת", "אחות", "אשה", "קדים"]

def words : List String := paragraph10 ++ paragraph11
abbrev takesEffect (alreadyForbidden newProhibition : Bool) := newProhibition && !alreadyForbidden
abbrev sisterProhibitionFirst (livingMarriedAt deadMarriedAt : Nat) := decide (livingMarriedAt < deadMarriedAt)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["רבא", "אמר", "טעמייהו"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 5).take 5 = ["דאין", "איסור", "חל", "על", "איסור"]) ∧
    (takesEffect true n = false ∧ (takesEffect false n = true ↔ n = true)) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 28).take 9 = ["נשא", "חי", "ואחר", "כך", "נשא", "מת", "אחות", "אשה", "קדים"]) ∧
    (sisterProhibitionFirst 1 2 = true ∧ sisterProhibitionFirst 2 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SisterProhibitionCameFirst
