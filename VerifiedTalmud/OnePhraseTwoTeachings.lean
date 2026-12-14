import VerifiedTalmud.Catalog
/-! 60b:3–4. The flags mark a teaching drawn from “has had no” and one from “to a man”. Rabbi Yosei, who holds like Rabbi Meir about one injured by wood, reads the phrase for two teachings. One is learned from “has had no” and one from “to a man”; either part alone yields one teaching. -/
namespace Talmud.OnePhraseTwoTeachings
open Catalog

def paragraph3 : List String := ["ורבי", "יוסי", "מדשבקיה", "לבר", "זוגיה", "מכלל", "דבמוכת", "עץ", "כרבי", "מאיר", "סבירא", "ליה", "מנא", "ליה", "מלא", "היתה", "לאיש"]
def paragraph4 : List String := ["והא", "אפיקתיה", "חד", "מלא", "היתה", "וחד", "מלאיש"]

def words : List String := paragraph3 ++ paragraph4
abbrev derivations (fromLoHayta fromLaIsh : Bool) : Nat := (if fromLoHayta then 1 else 0) + (if fromLaIsh then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 0).take 3 = ["ורבי", "יוסי", "מדשבקיה"]) else
  if p = «rabbi-meir» then decide ((words.drop 8).take 2 = ["כרבי", "מאיר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 12).take 5 = ["מנא", "ליה", "מלא", "היתה", "לאיש"]) ∧
    (derivations true true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 19).take 5 = ["חד", "מלא", "היתה", "וחד", "מלאיש"]) ∧
    (derivations true false = 1 ∧ derivations false true = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OnePhraseTwoTeachings
