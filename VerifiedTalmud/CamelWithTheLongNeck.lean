import VerifiedTalmud.Catalog
/-! 20b:18–19. Rav Aḥa bar Rav Huna reports Rav Sheshet: a camel differs because its neck is long, so a ruling about a camel proves nothing for a cow. Its head and most of its body. The Gemara answers that this animal too is a camel. -/
namespace Talmud.CamelWithTheLongNeck
open Catalog

def paragraph18 : List String := ["אמר", "רב", "אחא", "בר", "רב", "הונא", "אמר", "רב", "ששת", "שאני", "גמל", "הואיל", "וצוארו", "ארוך"]
def paragraph19 : List String := ["ת\"ש", "בהמה", "שראשה", "ורובה", "בפנים", "אובסין", "אותה", "מבפנים", "והא", "אבוס", "כמאן", "דנקיט", "מנא", "ונקיט", "לה", "וקא", "בעינן", "ראשו", "ורובו", "מאי", "בהמה", "נמי", "דקתני", "גמל"]

def words : List String := paragraph18 ++ paragraph19
abbrev provesForCow (requiresHeadAndMost caseIsCamel : Bool) := requiresHeadAndMost && !caseIsCamel
abbrev mayStuff (headInside mostInside : Bool) := headInside && mostInside

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-rav-huna» then decide ((words.drop 1).take 5 = ["רב", "אחא", "בר", "רב", "הונא"]) else
  if p = «rav-sheshet» then decide ((words.drop 6).take 3 = ["אמר", "רב", "ששת"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-aha-b-rav-huna» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 9).take 5 = ["שאני", "גמל", "הואיל", "וצוארו", "ארוך"]) ∧
    (provesForCow true c = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (h m : Bool) :
    (inPassage «rav-aha-b-rav-huna» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 15).take 7 = ["בהמה", "שראשה", "ורובה", "בפנים", "אובסין", "אותה", "מבפנים"] ∧
     (words.drop 33).take 5 = ["מאי", "בהמה", "נמי", "דקתני", "גמל"]) ∧
    (mayStuff h m = true ↔ h = true ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases m <;> decide

end Talmud.CamelWithTheLongNeck
