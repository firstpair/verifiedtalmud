import VerifiedTalmud.Catalog
/-! 53b:11. The traditional bilingual wordplay represented in normalized consonants. The two glosses are supplied by the explanatory reading. -/
namespace Talmud.AsyanWordPairs
open Catalog

def words : List String := ["רבי", "יוסי", "בר", "אסיין", "כי", "הוה", "משתעי", "בלשון", "חכמה", "אמר", "עשו", "לי", "שור", "במשפט", "בטור", "מסכן"]

inductive Hint where | ox | judgment | hill | poor deriving DecidableEq
def sounds : Hint → String
  | .ox => "תר"
  | .judgment => "דין"
  | .hill => "חר"
  | .poor => "דל"
def combine (a b : Hint) := sounds a ++ sounds b

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-asyan» then decide ((words.drop 0).take 4 = ["רבי", "יוסי", "בר", "אסיין"]) else
  false

theorem beets (a b : Hint) :
    (inPassage «rabbi-yose-b-asyan» = true ∧
     (words.drop 10).take 4 = ["עשו", "לי", "שור", "במשפט"]) ∧
    (combine a b = "תרדין" ↔ a = .ox ∧ b = .judgment) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem mustard (a b : Hint) :
    (inPassage «rabbi-yose-b-asyan» = true ∧
     (words.drop 14).take 2 = ["בטור", "מסכן"]) ∧
    (combine a b = "חרדל" ↔ a = .hill ∧ b = .poor) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.AsyanWordPairs
