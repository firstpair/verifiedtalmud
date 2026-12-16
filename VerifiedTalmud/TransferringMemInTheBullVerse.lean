import VerifiedTalmud.Catalog
/-! 25a:8. Move one initial letter from the first token to the front of the second. The new reading locates the source of collection in the bull. Move the first letter past exactly two letters. The intervening pair and the entire suffix keep their order. -/
namespace Talmud.TransferringMemInTheBullVerse
open Catalog

def words : List String := ["אלא", "מדם", "הפר", "דם", "מהפר", "יקבלנו", "וקסבר", "גורעין", "ומוסיפין", "ודורשין"]

abbrev source348 := (words.drop 1).take 2
abbrev target348 := (words.drop 3).take 2
abbrev move348 (x y : String) := [String.ofList (x.toList.drop 1), String.ofList (x.toList.take 1 ++ y.toList)]

theorem textualCase  :
    ((words.drop 1).take 5 = ["מדם", "הפר", "דם", "מהפר", "יקבלנו"]) ∧
    (source348 = ["מדם","הפר"] ∧ move348 "מדם" "הפר" = target348) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 3 = ["גורעין", "ומוסיפין", "ודורשין"]) ∧
    (let xs := source348.flatMap String.toList; (target348.flatMap String.toList) = (xs.drop 1).take 2 ++ xs.take 1 ++ xs.drop 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TransferringMemInTheBullVerse
