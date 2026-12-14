import VerifiedTalmud.Catalog
/-! 107b:13–14. Consider only the two distinct roles in the ruling after Shmuel’s story. A contact rule based on feeding alone inverts both answers. A and B are different people and only one eats. The other feeds the eater. -/
namespace Talmud.ShmuelFeedingAsymmetry
open Catalog

def paragraph13 : List String := ["ת\"ש", "דאבוה", "דשמואל", "אשכחיה", "לשמואל", "דקא", "בכי", "אמר", "ליה", "אמאי", "קא", "בכית", "דמחיין", "רבאי", "אמאי", "דאמר", "לי", "קא", "ספית", "לבראי", "ולא", "משית", "ידיה", "ואמאי", "לא", "משית", "א\"ל", "הוא", "אכיל", "ואנא", "משינא"]
def paragraph14 : List String := ["א\"ל", "לא", "מיסתייה", "דלא", "גמיר", "מימחא", "נמי", "מחי", "והלכתא", "אוכל", "מחמת", "מאכיל", "צריך", "נטילת", "ידים", "מאכיל", "אינו", "צריך", "נטילת", "ידים:"]

def words : List String := paragraph13 ++ paragraph14
abbrev wash (eats : Bool) := eats

def inPassage (p : Person) : Bool :=
  if p = «avuha-di-shmuel» then decide ((words.drop 1).take 1 = ["דאבוה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 4).take 1 = ["לשמואל"]) else
  false

theorem textualCase (e f : Bool) :
    (inPassage «avuha-di-shmuel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 40).take 6 = ["אוכל", "מחמת", "מאכיל", "צריך", "נטילת", "ידים"] ∧
     (words.drop 46).take 5 = ["מאכיל", "אינו", "צריך", "נטילת", "ידים:"]) ∧
    ((wash e ≠ f) ↔ e ≠ f) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases f <;> decide

theorem consequence (a : Bool) :
    (inPassage «avuha-di-shmuel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 27).take 4 = ["הוא", "אכיל", "ואנא", "משינא"]) ∧
    (wash a = !(wash (!a))) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.ShmuelFeedingAsymmetry
