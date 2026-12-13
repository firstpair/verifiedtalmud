import VerifiedTalmud.Catalog
/-! 102b:9. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.RavaLearnedFromElazar
open Catalog

def words : List String := ["אמר", "רבא", "האי", "דינא", "מרבי", "אלעזר", "ברבי", "שמעון", "גמירנא", "דאמר", "בבית", "הכסא", "דנתה", "בא", "טבול", "יום", "ואמר", "תן", "לי", "ממנחה", "ואוכל"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rava» then atWords ["רבא"] else
  if p = «rabbi-elazar-b-shimon» then atWords ["מרבי", "אלעזר", "ברבי", "שמעון"] else
  []

theorem credit :
    witness «rava» = [1] ∧
    witness «rabbi-elazar-b-shimon» = [4] ∧
    atWords ["האי", "דינא"] = [2] ∧
    atWords ["גמירנא"] = [8] := by decide

theorem request :
    witness «rava» = [1] ∧
    witness «rabbi-elazar-b-shimon» = [4] ∧
    atWords ["בא", "טבול", "יום"] = [13] ∧
    atWords ["תן", "לי", "ממנחה", "ואוכל"] = [17] := by decide

end Talmud.RavaLearnedFromElazar
