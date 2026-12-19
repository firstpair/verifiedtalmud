import VerifiedTalmud.Catalog
/-! 31a:5. Vowed. The flag says whether gentile. -/
namespace Talmud.ChildrenOfNoah
open Catalog

def words : List String := ["מתני׳", "קונם", "שאיני", "נהנה", "לבני", "נוח", "מותר", "בישראל", "ואסור", "בנוכרים"]

abbrev forbidden4368 (gentile : Bool) : Bool := gentile

theorem textualCase  :
    ((words.drop 1).take 5 = ["קונם", "שאיני", "נהנה", "לבני", "נוח"]) ∧
    (forbidden4368 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 4 = ["מותר", "בישראל", "ואסור", "בנוכרים"]) ∧
    (forbidden4368 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ChildrenOfNoah
