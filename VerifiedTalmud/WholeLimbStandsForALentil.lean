import VerifiedTalmud.Catalog
/-! 43b:17–18. Whole limbs have no minimum measure: even less than a lentil-bulk of a creeping animal imparts impurity, while plain flesh needs the lentil-bulk. Sizes are in arbitrary units with the lentil-bulk as 2. If the limb lacked even a little it would not impart impurity, so a whole limb stands in place of a lentil-bulk. The flags mark a limb and that it is complete. -/
namespace Talmud.WholeLimbStandsForALentil
open Catalog

def paragraph17 : List String := ["ושרץ", "לא", "מטמא", "במשהו", "והא", "אנן", "תנן", "האברים", "אין", "להם", "שיעור", "פחות", "מכזית", "בשר", "המת", "ופחות", "מכזית", "בשר", "נבלה", "ופחות", "מכעדשה", "מן", "השרץ"]
def paragraph18 : List String := ["שאני", "אבר", "דכוליה", "במקום", "עדשה", "קאי", "דהא", "אילו", "חסר", "פורתא", "אבר", "מי", "קמטמיא"]

def words : List String := paragraph17 ++ paragraph18
abbrev imparts (isWholeLimb : Bool) (size minimum : Nat) : Bool := isWholeLimb || decide (minimum ≤ size)
abbrev limbImparts (isLimb complete : Bool) : Bool := isLimb && complete

theorem textualCase  :
    ((words.drop 19).take 4 = ["ופחות", "מכעדשה", "מן", "השרץ"]) ∧
    (imparts true 1 2 = true ∧ imparts false 1 2 = false ∧ imparts false 2 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    ((words.drop 29).take 7 = ["דהא", "אילו", "חסר", "פורתא", "אבר", "מי", "קמטמיא"]) ∧
    (limbImparts true c = c ∧ limbImparts false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.WholeLimbStandsForALentil
