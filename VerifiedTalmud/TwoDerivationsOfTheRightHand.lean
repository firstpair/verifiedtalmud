import VerifiedTalmud.Catalog
/-! 10b:2–4. One teaches the right hand for removing the handful, the other for sanctifying it in a service vessel. The first flag marks a requirement to sanctify the handful, the second validity with the left hand. For Rabbi Shimon either sanctification is not required or the left hand is valid, so Rava’s analogy seems superfluous. Rabbi Shimon is the tanna Rabbi Shimon bar Yoḥai. -/
namespace Talmud.TwoDerivationsOfTheRightHand
open Catalog

def paragraph2 : List String := ["ואלא", "הא", "דאמר", "רבא", "יד", "יד", "לקמיצה", "למה", "לי", "מכהונה", "נפקא"]
def paragraph3 : List String := ["חד", "לקומץ", "וחד", "לקידוש", "קומץ"]
def paragraph4 : List String := ["לרבי", "שמעון", "דלא", "בעי", "קידוש", "קומץ", "ולמאן", "דאמר", "נמי", "דבעי", "קידוש", "קומץ", "לר'", "שמעון", "ובשמאל", "אכשורי", "מכשר", "יד", "יד", "דרבא", "למה", "לי"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev rightHandRules (handful sanctifying : Bool) : Nat := (if handful then 1 else 0) + (if sanctifying then 1 else 0)
abbrev needsAnalogy (requiresSanctification leftValid : Bool) : Bool := requiresSanctification && !leftValid

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 2 = ["דאמר", "רבא"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 16).take 2 = ["לרבי", "שמעון"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 11).take 5 = ["חד", "לקומץ", "וחד", "לקידוש", "קומץ"]) ∧
    (rightHandRules true true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s l : Bool) :
    (inPassage «rava» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 16).take 6 = ["לרבי", "שמעון", "דלא", "בעי", "קידוש", "קומץ"]) ∧
    (needsAnalogy false l = false ∧ needsAnalogy s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases l <;> decide

end Talmud.TwoDerivationsOfTheRightHand
