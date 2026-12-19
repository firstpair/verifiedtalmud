import VerifiedTalmud.Catalog
/-! 119b:1–2. The Gemara asks. No such thing. -/
namespace Talmud.TwoGuardsCombine
open Catalog

def paragraph1 : List String := ["שני", "שומרין", "מהו", "שיצטרפו"]
def paragraph2 : List String := ["היכי", "דמי", "אילימא", "בזה", "על", "גב", "זה", "ומי", "איכא", "שומר", "על", "גב", "שומר"]

def words : List String := paragraph1 ++ paragraph2
abbrev guardOnGuard3515 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 4 = ["שני", "שומרין", "מהו", "שיצטרפו"]) ∧
    (guardOnGuard3515 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 6 = ["ומי", "איכא", "שומר", "על", "גב", "שומר"]) ∧
    (guardOnGuard3515 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoGuardsCombine
