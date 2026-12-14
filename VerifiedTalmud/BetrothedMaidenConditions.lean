import VerifiedTalmud.Catalog
/-! 48b:15. Each flag is one of the three terms of the verse, read as excluding its opposite. A woman who has entered the wedding canopy is no longer merely betrothed. -/
namespace Talmud.BetrothedMaidenConditions
open Catalog

def words : List String := ["אמר", "רבא", "אמר", "לי", "אמי", "חופה", "בהדיא", "כתיבא", "(דברים", "כב,", "כג)", "כי", "יהיה", "נערה", "בתולה", "מאורשה", "לאיש", "נערה", "ולא", "בוגרת", "בתולה", "ולא", "בעולה", "מאורשה", "ולא", "נשואה"]

abbrev covered (maiden virgin betrothed : Bool) := maiden && virgin && betrothed

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (a b c : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 17).take 9 = ["נערה", "ולא", "בוגרת", "בתולה", "ולא", "בעולה", "מאורשה", "ולא", "נשואה"]) ∧
    (covered a b c = true ↔ a = true ∧ b = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 5).take 3 = ["חופה", "בהדיא", "כתיבא"]) ∧
    (covered a b false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.BetrothedMaidenConditions
