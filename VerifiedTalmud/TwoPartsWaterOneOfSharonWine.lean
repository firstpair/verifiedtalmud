import VerifiedTalmud.Catalog
/-! 19a:4–5. The first flag says the blood is in the black category, the second that it is as deep as ink or deeper. Deeper is impure, paler is pure. Two parts water to one part Sharon wine; the numbers are parts of water and of wine. -/
namespace Talmud.TwoPartsWaterOneOfSharonWine
open Catalog

def paragraph4 : List String := ["איזהו", "אדום", "כדם", "המכה", "שחור", "כחרת", "עמוק", "מכן", "טמא", "דיהה", "מכן", "טהור", "וכקרן", "כרכום", "כברור", "שבו"]
def paragraph5 : List String := ["וכמימי", "אדמה", "מבקעת", "בית", "כרם", "ומיצף", "מים", "וכמזוג", "שני", "חלקים", "מים", "ואחד", "יין", "מן", "היין", "השרוני"]

def words : List String := paragraph4 ++ paragraph5
abbrev impureShade (blackish deeperThanInk : Bool) : Bool := !blackish || deeperThanInk
abbrev mixedRight (water wine : Nat) : Bool := water == 2 * wine

theorem textualCase  :
    ((words.drop 4).take 8 = ["שחור", "כחרת", "עמוק", "מכן", "טמא", "דיהה", "מכן", "טהור"]) ∧
    (impureShade true true = true ∧ impureShade true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 23).take 9 = ["וכמזוג", "שני", "חלקים", "מים", "ואחד", "יין", "מן", "היין", "השרוני"]) ∧
    (mixedRight 2 1 = true ∧ mixedRight 1 1 = false ∧ mixedRight 4 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoPartsWaterOneOfSharonWine
