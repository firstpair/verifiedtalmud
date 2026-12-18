import VerifiedTalmud.Catalog
/-! 57b:1. A broad katla; the flag says whether the strap is broad. To appear full-bodied. -/
namespace Talmud.TheKatlaStrap
open Catalog

def words : List String := ["הכא", "בקטלא", "עסקינן", "דאשה", "חונקת", "את", "עצמה", "דניחא", "לה", "שתראה", "כבעלת", "בשר:"]

abbrev tightens2780 (broad : Bool) : Bool := broad

theorem textualCase  :
    ((words.drop 0).take 3 = ["הכא", "בקטלא", "עסקינן"]) ∧
    (tightens2780 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 5 = ["דניחא", "לה", "שתראה", "כבעלת", "בשר:"]) ∧
    (tightens2780 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheKatlaStrap
