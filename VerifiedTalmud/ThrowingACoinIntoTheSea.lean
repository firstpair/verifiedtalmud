import VerifiedTalmud.Catalog
/-! 98a:3–4. The first flag records clear water where the coin is visible; the second that it was pushed, not taken in hand. Otherwise he is liable. For tithe the money must be at hand; a coin in the sea is not, though it is still there. The flag records money at hand. -/
namespace Talmud.ThrowingACoinIntoTheSea
open Catalog

def paragraph3 : List String := ["אמר", "רבה", "הזורק", "מטבע", "של", "חבירו", "לים", "הגדול", "פטור", "מאי", "טעמא", "אמר", "הא", "מנח", "קמך", "אי", "בעית", "שקליה", "והני", "מילי", "בצלולין", "דקא", "חזי", "ליה", "אבל", "עכורין", "דלא", "קחזי", "ליה", "לא", "והני", "מילי", "דאדייה", "אדויי", "אבל", "שקליה", "בידיה", "מיגזל", "גזליה", "השבה", "בעי", "מיעבד"]
def paragraph4 : List String := ["מתיב", "רבא", "אין", "מחללין", "על", "מעות", "שאינן", "ברשותו", "כיצד", "היו", "לו", "מעות", "בקסטרא", "או", "בהר", "המלך", "או", "שנפל", "כיסו", "לים", "הגדול", "אין", "מחללין", "אמר", "רבה", "שאני", "לענין", "מעשר", "דבעינן", "מצוי", "בידך", "דרחמנא", "אמר", "(דברים", "יד,", "כה)", "וצרת", "הכסף", "בידך", "וליכא"]

def words : List String := paragraph3 ++ paragraph4
abbrev throwerLiable (clearWater pushedNotTaken : Bool) := !(clearWater && pushedNotTaken)
abbrev mayRedeemWith (inHand : Bool) := inHand

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 0).take 3 = ["אמר", "רבה", "הזורק"]) else
  if p = «rava» then decide ((words.drop 42).take 3 = ["מתיב", "רבא", "אין"]) else
  false

theorem textualCase (p c : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rava» = true ∧
     (words.drop 2).take 7 = ["הזורק", "מטבע", "של", "חבירו", "לים", "הגדול", "פטור"]) ∧
    (throwerLiable true true = false ∧ throwerLiable false p = true ∧ throwerLiable c false = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases c <;> decide

theorem consequence (x : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rava» = true ∧
     (words.drop 67).take 6 = ["שאני", "לענין", "מעשר", "דבעינן", "מצוי", "בידך"]) ∧
    (mayRedeemWith false = false ∧ throwerLiable true true = !mayRedeemWith true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.ThrowingACoinIntoTheSea
