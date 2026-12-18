import VerifiedTalmud.Catalog
/-! 105a:16. The flag says whether he raised it. Yes. -/
namespace Talmud.AfterRaisingHeResolved
open Catalog

def words : List String := ["(בתר", "דבעיא", "הדר", "פשטה)"]

abbrev resolved2804 (raised : Bool) : Bool := raised

theorem textualCase  :
    ((words.drop 0).take 4 = ["(בתר", "דבעיא", "הדר", "פשטה)"]) ∧
    (resolved2804 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 0).take 4 = ["(בתר", "דבעיא", "הדר", "פשטה)"]) ∧
    (resolved2804 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AfterRaisingHeResolved
