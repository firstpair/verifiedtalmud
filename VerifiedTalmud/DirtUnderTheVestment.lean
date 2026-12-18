import VerifiedTalmud.Catalog
/-! 19a:15–16. The flag says whether it is dirt rather than dust. Dust, and the armpit gap. -/
namespace Talmud.DirtUnderTheVestment
open Catalog

def paragraph15 : List String := ["עפר", "מהו", "שיחוץ", "עפר", "ודאי", "חייץ", "אלא", "אבק", "עפר", "מהו"]
def paragraph16 : List String := ["בית", "השחי", "מהו", "שיחוץ", "על", "בשרו", "בעינן", "והא", "ליכא", "או", "דלמא", "דרך", "לבישה", "בכך"]

def words : List String := paragraph15 ++ paragraph16
abbrev interposes2294 (dirt : Bool) : Bool := dirt

theorem textualCase  :
    ((words.drop 3).take 3 = ["עפר", "ודאי", "חייץ"]) ∧
    (interposes2294 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 4 = ["אלא", "אבק", "עפר", "מהו"]) ∧
    (interposes2294 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DirtUnderTheVestment
