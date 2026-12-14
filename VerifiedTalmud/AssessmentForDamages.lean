import VerifiedTalmud.Catalog
/-! 91a:15–16. A true flag marks an object that can be handed to the court and the witnesses for assessment. The Gemara concludes that damages require assessment. Rava awards the whole assessed amount, both halves of the day. -/
namespace Talmud.AssessmentForDamages
open Catalog

def paragraph15 : List String := ["ת\"ש", "שמעון", "התימני", "אומר", "מה", "אגרוף", "מיוחד", "שמסור", "לעדה", "ולעדים", "אף", "כל", "מיוחד", "שמסור", "לעדה", "ולעדים", "שמע", "מינה", "יש", "אומד", "לנזקין", "שמע", "מינה:"]
def paragraph16 : List String := ["אמר", "מר", "אמדוהו", "והבריא", "נותנין", "לו", "כל", "מה", "שאמדוהו", "מסייע", "ליה", "לרבא", "דאמר", "רבא", "האי", "מאן", "דאמדוהו", "לכולי", "יומא", "ואיתפח", "לפלגא", "דיומא", "וקא", "עביד", "עבידתא", "יהבינן", "ליה", "דכולי", "יומא", "מן", "שמיא", "הוא", "דרחמי", "עליה:"]

def words : List String := paragraph15 ++ paragraph16
abbrev liableFor (fitToBeAssessed : Bool) := fitToBeAssessed

def inPassage (p : Person) : Bool :=
  if p = «shimon-hatimni» then decide ((words.drop 1).take 2 = ["שמעון", "התימני"]) else
  if p = «rava» then decide ((words.drop 36).take 1 = ["רבא"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «shimon-hatimni» = true ∧
     inPassage «rava» = true ∧
     (words.drop 4).take 6 = ["מה", "אגרוף", "מיוחד", "שמסור", "לעדה", "ולעדים"]) ∧
    (liableFor h = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (assessed paid half : Nat) :
    (inPassage «shimon-hatimni» = true ∧
     inPassage «rava» = true ∧
     (words.drop 39).take 6 = ["דאמדוהו", "לכולי", "יומא", "ואיתפח", "לפלגא", "דיומא"]) ∧
    (assessed = half + half → paid = assessed → paid = 2*half) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.AssessmentForDamages
