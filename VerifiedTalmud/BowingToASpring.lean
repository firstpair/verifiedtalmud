import VerifiedTalmud.Catalog
/-! 47a:18–19. First flag: he bowed to his reflection; second: the water is the very water present when he bowed. He bowed to the water, so the question is only about that water. The Hebrew reads בעי רבה (Rabba); the English says Rava. Option 1: he bowed to the water before him, which has since flowed away; option 2: he bowed to the flow of water as a whole. -/
namespace Talmud.BowingToASpring
open Catalog

def paragraph18 : List String := ["בעי", "רבה", "המשתחוה", "למעין", "מימיו", "מהו", "לנסכים", "מאי", "קא", "מיבעיא", "ליה", "אילימא", "לבבואה", "קא", "סגיד", "או", "דלמא", "למיא", "קא", "סגיד", "ותיבעי", "ליה", "ספל", "להדיוט"]
def paragraph19 : List String := ["לעולם", "למיא", "קא", "סגיד", "והכי", "קמבעיא", "ליה", "למיא", "דקמיה", "קא", "סגיד", "וקמאי", "קמאי", "אזדו", "או", "דלמא", "לדברונא", "דמיא", "קא", "סגיד"]

def words : List String := paragraph18 ++ paragraph19
abbrev waterForbidden (bowedToReflection firstWaters : Bool) : Bool := !bowedToReflection && firstWaters
abbrev dilemma (toPresentWater : Bool) : Nat := if toPresentWater then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 1).take 1 = ["רבה"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 24).take 4 = ["לעולם", "למיא", "קא", "סגיד"]) ∧
    (waterForbidden false true = true ∧ waterForbidden true f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence  :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 32).take 12 = ["דקמיה", "קא", "סגיד", "וקמאי", "קמאי", "אזדו", "או", "דלמא", "לדברונא", "דמיא", "קא", "סגיד"]) ∧
    (dilemma true = 1 ∧ dilemma false = 2 ∧ waterForbidden false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BowingToASpring
