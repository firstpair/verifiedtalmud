import VerifiedTalmud.Catalog
/-! 95b:1. The flags say whether applied in order and separately. Invalid. -/
namespace Talmud.SevenSubstancesInOrder
open Catalog

def words : List String := ["וכי", "תימא", "דמבלע", "להו", "בהדי", "שבעה", "סממנין", "ומעבר", "להו", "לכולהו", "כחד", "והתנן", "העבירן", "שלא", "כסדרן", "או", "שהעביר", "שבעתן", "כאחד", "לא", "עשה", "ולא", "כלום"]

abbrev valid2882 (inOrder separately : Bool) : Bool := inOrder && separately

theorem textualCase  :
    ((words.drop 0).take 7 = ["וכי", "תימא", "דמבלע", "להו", "בהדי", "שבעה", "סממנין"]) ∧
    (valid2882 true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 8 = ["או", "שהעביר", "שבעתן", "כאחד", "לא", "עשה", "ולא", "כלום"]) ∧
    (valid2882 true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SevenSubstancesInOrder
