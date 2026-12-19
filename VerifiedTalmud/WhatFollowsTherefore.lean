import VerifiedTalmud.Catalog
/-! 48a:22. Therefore. Therefore. -/
namespace Talmud.WhatFollowsTherefore
open Catalog

def words : List String := ["ומה", "כתיב", "אחריו", "לכן"]

abbrev next3670 : String := "therefore"

theorem textualCase  :
    ((words.drop 0).take 3 = ["ומה", "כתיב", "אחריו"]) ∧
    (next3670 = "therefore") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 1 = ["לכן"]) ∧
    (next3670 = "therefore") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhatFollowsTherefore
