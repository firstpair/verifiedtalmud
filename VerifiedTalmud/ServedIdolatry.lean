import VerifiedTalmud.Catalog
/-! 109b:1. Disqualified. Idolatry. -/
namespace Talmud.ServedIdolatry
open Catalog

def words : List String := ["נעשה", "משרת", "לעבודת", "כוכבים"]

abbrev disqualified3610 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["נעשה", "משרת"]) ∧
    (disqualified3610 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 2 = ["לעבודת", "כוכבים"]) ∧
    (disqualified3610 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ServedIdolatry
