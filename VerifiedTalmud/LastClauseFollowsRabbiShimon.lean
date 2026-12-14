import VerifiedTalmud.Catalog
/-! 6b:4. Clauses are numbered: 1 is the first clause (the mishna on 2a), 2 the clause here; the flag says the mishna’s wording teaches the point. The first clause has been explained as not following Rabbi Shimon (taken to be Rabbi Shimon bar Yoḥai), whatever the wording. One might think the last clause also departs from Rabbi Shimon; the mishna teaches that it follows him, so the two clauses differ. -/
namespace Talmud.LastClauseFollowsRabbiShimon
open Catalog

def words : List String := ["אצטריך", "סד\"א", "הואיל", "ואוקימנא", "לרישא", "דלא", "כר\"ש", "סיפא", "נמי", "דלא", "כר\"ש", "קמ\"ל"]

abbrev followsShimon (clause : Nat) (taught : Bool) : Bool := if clause = 1 then false else taught

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 5).take 2 = ["דלא", "כר\"ש"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 2).take 5 = ["הואיל", "ואוקימנא", "לרישא", "דלא", "כר\"ש"]) ∧
    (followsShimon 1 t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 7).take 5 = ["סיפא", "נמי", "דלא", "כר\"ש", "קמ\"ל"]) ∧
    (followsShimon 2 true = true ∧ followsShimon 2 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LastClauseFollowsRabbiShimon
