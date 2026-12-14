import VerifiedTalmud.Catalog
/-! 69b:6–7. Count each pairing of plants with its exception as one. The second flag marks a tree tall enough to be climbed with a rope. -/
namespace Talmud.TreeClimbedByRope
open Catalog

def paragraph6 : List String := ["אילני", "וגופני", "לבר", "מאילני", "אילני", "ודיקלי", "לבר", "מאילני", "גופני", "ודיקלי", "לבר", "מגופני"]
def paragraph7 : List String := ["אמר", "רב", "כל", "שעולין", "לו", "בחבל", "הוי", "שיור", "כל", "שאין", "עולין", "לו", "בחבל", "לא", "הוי", "שיור"]

def words : List String := paragraph6 ++ paragraph7
abbrev retained (excluded climbedByRope : Bool) := excluded && climbedByRope

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 12).take 3 = ["אמר", "רב", "כל"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rav» = true ∧
     (words.drop 0).take 4 = ["אילני", "וגופני", "לבר", "מאילני"] ∧
     (words.drop 4).take 4 = ["אילני", "ודיקלי", "לבר", "מאילני"] ∧
     (words.drop 8).take 4 = ["גופני", "ודיקלי", "לבר", "מגופני"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (r : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 14).take 6 = ["כל", "שעולין", "לו", "בחבל", "הוי", "שיור"]) ∧
    (retained true r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TreeClimbedByRope
