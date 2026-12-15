import VerifiedTalmud.Catalog
/-! 41b:6–7. Flags: he was taken out by force, and he was returned. One taken beyond the limit by gentiles or an evil spirit has only four cubits. Same flags. Returned, it is as though he never left and keeps his full two thousand cubits. -/
namespace Talmud.FastingOnFridayAndForcedRemoval
open Catalog

def paragraph6 : List String := ["מתני׳", "מי", "שהוציאוהו", "נכרים", "או", "רוח", "רעה", "אין", "לו", "אלא", "ד'", "אמות"]
def paragraph7 : List String := ["החזירוהו", "כאילו", "לא", "יצא"]

def words : List String := paragraph6 ++ paragraph7
abbrev cubitsAllowed (forcedOut returned : Bool) : Nat := if forcedOut && !returned then 4 else 2000

theorem textualCase  :
    ((words.drop 1).take 6 = ["מי", "שהוציאוהו", "נכרים", "או", "רוח", "רעה"]) ∧
    (cubitsAllowed true false = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 4 = ["החזירוהו", "כאילו", "לא", "יצא"]) ∧
    (cubitsAllowed true true = 2000 ∧ cubitsAllowed false true = 2000) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FastingOnFridayAndForcedRemoval
