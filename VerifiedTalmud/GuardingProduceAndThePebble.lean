import VerifiedTalmud.Catalog
/-! 104a:18–19. The first flag marks guarding in the usual manner, the second clapping, slapping or dancing as on weekdays. He guards as usual but without clapping or dancing. View 0 is producing a sound; view 1 is the decree lest he pick up a pebble to throw. Rav Aḥa bar Ya’akov gives view 1, not view 0. -/
namespace Talmud.GuardingProduceAndThePebble
open Catalog

def paragraph18 : List String := ["איתיביה", "המשמר", "פירותיו", "מפני", "העופות", "ודלעיו", "מפני", "החיה", "משמר", "כדרכו", "בשבת", "ובלבד", "שלא", "יספק", "ולא", "יטפח", "ולא", "ירקד", "כדרך", "שהן", "עושין", "בחול"]
def paragraph19 : List String := ["מאי", "טעמא", "לאו", "דקמוליד", "קלא", "וכל", "אולודי", "קלא", "אסיר", "אמר", "רב", "אחא", "בר", "יעקב", "גזירה", "שמא", "יטול", "צרור"]

def words : List String := paragraph18 ++ paragraph19
abbrev guardAllowed (usualManner clapsOrDances : Bool) : Bool := usualManner && !clapsOrDances
abbrev forbidReason (view : Nat) : Bool := view = 1

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-yaakov» then decide ((words.drop 32).take 4 = ["רב", "אחא", "בר", "יעקב"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 8).take 6 = ["משמר", "כדרכו", "בשבת", "ובלבד", "שלא", "יספק"]) ∧
    (guardAllowed true c = !c ∧ guardAllowed false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 36).take 4 = ["גזירה", "שמא", "יטול", "צרור"]) ∧
    (forbidReason 1 = true ∧ forbidReason 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GuardingProduceAndThePebble
