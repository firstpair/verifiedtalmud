import VerifiedTalmud.Catalog
/-! 124a:1. Two people’s hands. Suspend and flay. -/
namespace Talmud.FlayingOnShoulders
open Catalog

def words : List String := ["ידו", "על", "כתף", "חבירו", "ויד", "חבירו", "על", "כתיפו", "ותולה", "ומפשיט"]

abbrev hands3112 : Nat := 2

theorem textualCase  :
    ((words.drop 0).take 4 = ["ידו", "על", "כתף", "חבירו"]) ∧
    (hands3112 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 2 = ["ותולה", "ומפשיט"]) ∧
    (hands3112 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FlayingOnShoulders
