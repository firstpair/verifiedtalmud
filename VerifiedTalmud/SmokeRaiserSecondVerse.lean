import VerifiedTalmud.Catalog
/-! 53a:9. In Rav Yosef’s reply on 53a:10, the first verse already accounts for the leaf of the smoke-raising plant. The second verse is assigned to the root, distinguishing the two parts discussed. -/
namespace Talmud.SmokeRaiserSecondVerse
open Catalog

def words : List String := ["אמר", "מר", "ומניין", "שנותן", "בה", "מעלה", "עשן", "ת\"ל", "וכסה", "קרא", "לקרא"]

def context53ap10 : List String := ["אמר", "רב", "יוסף", "הכי", "קאמר", "אין", "לי", "אלא", "עלה", "מעלה", "עשן", "עיקר", "מעלה", "עשן", "מניין", "ת\"ל", "וכסה"]
inductive Part where
  | leaf | root
  deriving DecidableEq
def suppliedBySecond : Part → Bool
  | .leaf => false
  | .root => true
def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((context53ap10.drop 1).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 2).take 5 = ["ומניין", "שנותן", "בה", "מעלה", "עשן"]) ∧
    (suppliedBySecond .leaf = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Part) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 7).take 4 = ["ת\"ל", "וכסה", "קרא", "לקרא"]) ∧
    (suppliedBySecond p = true ↔ p = .root) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.SmokeRaiserSecondVerse
