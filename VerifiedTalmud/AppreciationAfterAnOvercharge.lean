import VerifiedTalmud.Catalog
/-! 83b:8. Use dinars and the three amounts in Rav Hisda’s example. Track the direction of the disparity only. The buyer’s option in this example follows original value. The later comparison is counterfactual. -/
namespace Talmud.AppreciationAfterAnOvercharge
open Catalog

def words : List String := ["גמ׳", "אמר", "רב", "חסדא", "מכר", "לו", "שוה", "חמש", "בשש", "והוקר", "ועמד", "על", "שמנה", "מי", "נתאנה", "לוקח", "לוקח", "יכול", "לחזור", "בו", "ולא", "מוכר", "משום"]

abbrev originalClaims (value price : Nat) := (decide (value < price),decide (price < value))

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 2).take 2 = ["רב", "חסדא"]) else
  false

theorem textualCase  :
    (inPassage «rav-chisda» = true ∧
     (words.drop 1).take 12 = ["אמר", "רב", "חסדא", "מכר", "לו", "שוה", "חמש", "בשש", "והוקר", "ועמד", "על", "שמנה"] ∧
     (words.drop 13).take 3 = ["מי", "נתאנה", "לוקח"]) ∧
    (8 - 6 = 2 * (6 - 5) ∧ originalClaims 5 6 = (true,false)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 9).take 4 = ["והוקר", "ועמד", "על", "שמנה"] ∧
     (words.drop 16).take 6 = ["לוקח", "יכול", "לחזור", "בו", "ולא", "מוכר"]) ∧
    (6 < n → originalClaims n 6 ≠ originalClaims 5 6) := by
  refine ⟨by decide, ?_⟩
  simp [originalClaims]; omega

end Talmud.AppreciationAfterAnOvercharge
