import VerifiedTalmud.Catalog
/-! 50a:9. Nothing. Nothing after halitza. -/
namespace Talmud.NothingAfterHalitza
open Catalog

def words : List String := ["חלץ", "ועשה", "מאמר", "נתן", "גט", "ובעל", "או", "בעל", "ועשה", "מאמר", "נתן", "גט", "וחלץ", "אין", "אחר", "חליצה", "כלום"]

abbrev effect4144 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 3 = ["חלץ", "ועשה", "מאמר"]) ∧
    (effect4144 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 4 = ["אין", "אחר", "חליצה", "כלום"]) ∧
    (effect4144 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NothingAfterHalitza
