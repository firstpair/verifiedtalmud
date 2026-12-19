import VerifiedTalmud.Catalog
/-! 22a:1–2. Head and body. Head attached. -/
namespace Talmud.HoldHeadWithBody
open Catalog

def paragraph1 : List String := ["אוחז", "בראש", "ובגוף", "ומזה", "אף", "כאן", "אוחז", "בראש", "ובגוף", "ומזה"]
def paragraph2 : List String := ["מאי", "קאמר", "הכי", "קאמר", "מה", "להלן", "כשהוא", "אחוז", "הראש", "בגוף", "מזה", "אף", "כאן", "כשהוא", "אחוז", "הראש", "בגוף", "מזה"]

def words : List String := paragraph1 ++ paragraph2
abbrev sprinkle4771 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["אוחז", "בראש", "ובגוף", "ומזה"]) ∧
    (sprinkle4771 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 16).take 5 = ["כשהוא", "אחוז", "הראש", "בגוף", "מזה"]) ∧
    (sprinkle4771 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HoldHeadWithBody
