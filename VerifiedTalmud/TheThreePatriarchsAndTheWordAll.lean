import VerifiedTalmud.Catalog
/-! 16b:18. The continuation pairs Abraham, Isaac and Jacob respectively with three expressions. The count of distinct expressions matches the introductory three. Use the three forms on 17a as explicit input. Each ends in the same two Hebrew letters despite the different prefixes. -/
namespace Talmud.TheThreePatriarchsAndTheWordAll
open Catalog

def words : List String := ["תנו", "רבנן", "שלשה", "הטעימן", "הקב\"ה", "בעולם", "הזה"]

abbrev forms151 := ["בכל","מכל","כל"]

theorem textualCase  :
    ((words.drop 0).take 7 = ["תנו", "רבנן", "שלשה", "הטעימן", "הקב\"ה", "בעולם", "הזה"]) ∧
    (words[2]? = some "שלשה" ∧ forms151.length = 3 ∧ forms151.Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 5 = ["שלשה", "הטעימן", "הקב\"ה", "בעולם", "הזה"]) ∧
    (forms151.map (fun s => s.toList.reverse.take 2) = List.replicate 3 "כל".toList.reverse) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheThreePatriarchsAndTheWordAll
