import VerifiedTalmud.Catalog
/-! 121b:12. The flag says whether slaughtered. No impurity. -/
namespace Talmud.StabbedNoImpurity
open Catalog

def words : List String := ["שחט", "בה", "אחד", "או", "רוב", "אחד", "אינה", "מטמאה", "טומאת", "אוכלין", "נחרה", "אין", "בה", "טומאה", "של", "כלום"]

abbrev impurity3782 (slaughtered : Bool) : Bool := slaughtered

theorem textualCase  :
    ((words.drop 0).take 10 = ["שחט", "בה", "אחד", "או", "רוב", "אחד", "אינה", "מטמאה", "טומאת", "אוכלין"]) ∧
    (impurity3782 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 6 = ["נחרה", "אין", "בה", "טומאה", "של", "כלום"]) ∧
    (impurity3782 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StabbedNoImpurity
