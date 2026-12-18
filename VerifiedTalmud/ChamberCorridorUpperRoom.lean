import VerifiedTalmud.Catalog
/-! 17b:1–2. All impure. Chamber, corridor, upper room. -/
namespace Talmud.ChamberCorridorUpperRoom
open Catalog

def paragraph1 : List String := ["אפילו", "מלא", "חרדל"]
def paragraph2 : List String := ["מתני׳", "משל", "משלו", "חכמים", "באשה", "החדר", "והפרוזדור", "והעלייה"]

def words : List String := paragraph1 ++ paragraph2
abbrev parts3360 : List String := ["chamber","corridor","upper room"]

theorem textualCase  :
    ((words.drop 0).take 3 = ["אפילו", "מלא", "חרדל"]) ∧
    (parts3360.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 7 = ["משל", "משלו", "חכמים", "באשה", "החדר", "והפרוזדור", "והעלייה"]) ∧
    (parts3360.head? = some "chamber") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ChamberCorridorUpperRoom
