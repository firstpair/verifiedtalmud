import VerifiedTalmud.Catalog
/-! 54b:6–7. The deceitful hunter, who keeps hunting without holding what he caught, will not live long; so a student who learns without reviewing. The first flag says he hunts, the second that he keeps the catch. Will a deceitful hunter have anything to roast? Such a man is a fool; deceit is a separate quality. The first flag says he is foolish, the second that he cheats. -/
namespace Talmud.DeceitfulHunterWillNotRoast
open Catalog

def paragraph6 : List String := ["אמר", "רב", "שיזבי", "משום", "רבי", "אלעזר", "בן", "עזריה", "מאי", "דכתיב", "(משלי", "יב,", "כז)", "לא", "יחרוך", "רמיה", "צידו", "לא", "יחיה", "ולא", "יאריך", "ימים", "צייד", "הרמאי"]
def paragraph7 : List String := ["רב", "ששת", "אמר", "צייד", "הרמאי", "יחרוך"]

def words : List String := paragraph6 ++ paragraph7
abbrev longLived (hunts keepsCatch : Bool) : Bool := hunts && keepsCatch
abbrev deceitful (fool cheats : Bool) : Bool := cheats

def inPassage (p : Person) : Bool :=
  if p = «rav-sheizvi» then decide ((words.drop 0).take 3 = ["אמר", "רב", "שיזבי"]) else
  if p = «rabbi-elazar-b-azaryah» then decide ((words.drop 5).take 4 = ["אלעזר", "בן", "עזריה", "מאי"]) else
  if p = «rav-sheshet» then decide ((words.drop 24).take 3 = ["רב", "ששת", "אמר"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav-sheizvi» = true ∧
     inPassage «rabbi-elazar-b-azaryah» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 17).take 7 = ["לא", "יחיה", "ולא", "יאריך", "ימים", "צייד", "הרמאי"]) ∧
    (longLived true true = true ∧ longLived h false = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav-sheizvi» = true ∧
     inPassage «rabbi-elazar-b-azaryah» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 27).take 3 = ["צייד", "הרמאי", "יחרוך"]) ∧
    (deceitful true false = false ∧ deceitful f true = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.DeceitfulHunterWillNotRoast
