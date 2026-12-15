import VerifiedTalmud.Catalog
/-! 16a:3–4. Fix the offspring in the latter clause. The challenged inference reads the unblemished qualification as permitting redemption upon blemish. Rav Huna can explain the qualification by parallel wording. Both readings deny redemption in the stated case. -/
namespace Talmud.ParallelWordingAndBlemishedOffspring
open Catalog

def paragraph3 : List String := ["היכי", "משכחת", "לה", "דמתפיסן", "לאותו", "זבח", "ונפדין", "במומן", "נימא", "תיהוי", "תיובתא", "דרב", "הונא"]
def paragraph4 : List String := ["אמר", "לך", "רב", "הונא", "ה\"ה", "דאפילו", "בעלי", "מומין", "אין", "נפדין", "ואיידי", "דתנא", "רישא", "נפדין", "תמימים", "תנא", "נמי", "סיפא", "אין", "נפדין", "תמימים", "ואיידי", "דתנא", "רישא", "לכל", "זבח", "שירצה", "תנא", "נמי", "סיפא", "לכל", "זבח", "שירצה:"]

def words : List String := paragraph3 ++ paragraph4
abbrev redeemable (inferContrast blemish : Bool) := inferContrast && blemish

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 15).take 2 = ["רב", "הונא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 6).take 7 = ["ונפדין", "במומן", "נימא", "תיהוי", "תיובתא", "דרב", "הונא"] ∧
     (words.drop 18).take 5 = ["דאפילו", "בעלי", "מומין", "אין", "נפדין"]) ∧
    (redeemable true b ≠ redeemable false b ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 23).take 11 = ["ואיידי", "דתנא", "רישא", "נפדין", "תמימים", "תנא", "נמי", "סיפא", "אין", "נפדין", "תמימים"]) ∧
    (redeemable c false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.ParallelWordingAndBlemishedOffspring
