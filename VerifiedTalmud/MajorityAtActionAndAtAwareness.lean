import VerifiedTalmud.Catalog
/-! 3a:13. Use the aligned analogy. The Rabbis look to the act while Rabbi Shimon also requires majority status upon awareness. Fix all other conditions of communal liability and vary the status at awareness. -/
namespace Talmud.MajorityAtActionAndAtAwareness
open Catalog

def words : List String := ["פשיטא", "מרובין", "ונתמעטו", "היינו", "פלוגתא", "דרבי", "שמעון", "ורבנן"]

abbrev obligation (shimon initial later : Bool) := initial && (!shimon || later)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 5).take 2 = ["דרבי", "שמעון"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 1).take 2 = ["מרובין", "ונתמעטו"]) ∧
    (obligation false true false = true ∧ obligation true true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (l : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 3).take 5 = ["היינו", "פלוגתא", "דרבי", "שמעון", "ורבנן"]) ∧
    (obligation false true l = obligation true true l ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.MajorityAtActionAndAtAwareness
