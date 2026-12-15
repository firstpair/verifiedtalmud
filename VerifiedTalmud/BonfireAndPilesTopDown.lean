import VerifiedTalmud.Catalog
/-! 101a:8–9. The flags mark that it is built from the top down and that the day is a Festival. On a Festival it is permitted only from the top down, since building from below resembles construction. Eggs, a cooking pot, a bed and a barrel: four. -/
namespace Talmud.BonfireAndPilesTopDown
open Catalog

def paragraph8 : List String := ["אמר", "רב", "יהודה", "האי", "מדורתא", "ממעלה", "למטה", "שרי", "ממטה", "למעלה", "אסיר"]
def paragraph9 : List String := ["וכן", "ביעתא", "וכן", "קידרא", "וכן", "פוריא", "וכן", "חביתא"]

def words : List String := paragraph8 ++ paragraph9
abbrev mayArrange (fromTopDown isFestival : Bool) : Bool := fromTopDown || !isFestival
abbrev sameRuleItems (eggs pot bed barrel : Nat) : Nat := eggs + pot + bed + barrel

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 2 = ["רב", "יהודה"]) else
  false

theorem textualCase (t f : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 5).take 6 = ["ממעלה", "למטה", "שרי", "ממטה", "למעלה", "אסיר"]) ∧
    (mayArrange t f = true ↔ t = true ∨ f = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases f <;> decide

theorem consequence (e p b r : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 11).take 8 = ["וכן", "ביעתא", "וכן", "קידרא", "וכן", "פוריא", "וכן", "חביתא"]) ∧
    (e = 1 → p = 1 → b = 1 → r = 1 → sameRuleItems e p b r = 4) := by
  refine ⟨by decide, ?_⟩
  unfold sameRuleItems
  omega

end Talmud.BonfireAndPilesTopDown
