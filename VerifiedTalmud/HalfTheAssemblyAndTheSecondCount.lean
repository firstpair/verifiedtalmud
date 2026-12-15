import VerifiedTalmud.Catalog
/-! 79b:17–18. Start with equal halves. Model only the second count proposed here, requiring the removed number not to exceed that half. Compare the reported views without assigning Rav Kahana a numbered identity. -/
namespace Talmud.HalfTheAssemblyAndTheSecondCount
open Catalog

def paragraph17 : List String := ["בראשון", "לא", "עבדי", "דהוו", "להו", "פלגא", "ופלגא", "ופלגא", "בראשון", "לא", "עבדי", "בשני", "נמי", "לא", "עבדי", "דל", "נשים", "מינייהו", "מן", "הטהורין", "הוו", "להו", "טמאין", "רובא", "ורובא", "לא", "עבדי", "בשני"]
def paragraph18 : List String := ["ולרב", "כהנא", "הא", "דתניא", "הרי", "שהיו", "ישראל", "מחצה", "טהורין", "ומחצה", "טמאין", "הללו", "עושין", "לעצמן", "והללו", "עושין", "לעצמן", "היכי", "מתריץ", "לה", "אמר", "לך", "רב", "כהנא", "תנאי", "היא", "איכא", "למ\"ד", "מחצה", "על", "מחצה", "כרוב", "ואיכא", "למ\"ד", "מחצה", "על", "מחצה", "אינו", "כרוב"]

def words : List String := paragraph17 ++ paragraph18
abbrev majority (inclusive : Bool) (impure pure : Nat) := pure < impure ∨ (inclusive = true ∧ pure = impure)

theorem textualCase (k n : Nat) :
    ((words.drop 15).take 9 = ["דל", "נשים", "מינייהו", "מן", "הטהורין", "הוו", "להו", "טמאין", "רובא"]) ∧
    (k ≤ n → (majority false n (n-k) ↔ 0 < k)) := by
  refine ⟨by decide, ?_⟩
  simp [majority]; omega

theorem consequence (a b : Nat) :
    ((words.drop 48).take 6 = ["אמר", "לך", "רב", "כהנא", "תנאי", "היא"] ∧
     (words.drop 54).take 13 = ["איכא", "למ\"ד", "מחצה", "על", "מחצה", "כרוב", "ואיכא", "למ\"ד", "מחצה", "על", "מחצה", "אינו", "כרוב"]) ∧
    ((majority true a b ∧ ¬ majority false a b) ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  simp [majority]; omega

end Talmud.HalfTheAssemblyAndTheSecondCount
