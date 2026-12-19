import VerifiedTalmud.Catalog
/-! 34b:1. Yes. Bills of divorce. -/
namespace Talmud.RelevantToBills
open Catalog

def words : List String := ["נפקא", "מינה", "לגיטי", "נשים:"]

abbrev relevant3886 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["נפקא", "מינה"]) ∧
    (relevant3886 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 2 = ["לגיטי", "נשים:"]) ∧
    (relevant3886 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RelevantToBills
