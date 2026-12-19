import VerifiedTalmud.Catalog
/-! 66a:4. As if he said. Knowingly. -/
namespace Talmud.AsIfHeSaidKnowingly
open Catalog

def words : List String := ["א\"ל", "נעשה", "כמאן", "דא\"ל", "מדעתיה", "אתמר:"]

abbrev knowing4097 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["א\"ל", "נעשה", "כמאן", "דא\"ל"]) ∧
    (knowing4097 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 2 = ["מדעתיה", "אתמר:"]) ∧
    (knowing4097 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AsIfHeSaidKnowingly
