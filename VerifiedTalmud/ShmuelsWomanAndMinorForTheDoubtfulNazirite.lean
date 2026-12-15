import VerifiedTalmud.Catalog
/-! 57b:4. Mar Zutra attaches Shmuel’s statement to the clause about a nazirite whose impurity and leprosy are both uncertain: he eats sacrificial food only after sixty days. The number is the day counted from the start of his naziriteship. The four shavings would round the corners of the head, which is forbidden to an adult man. Shmuel answers that the clause speaks of a woman or a minor. The first flag marks a male, the second a minor; for a woman the prohibition never applies. -/
namespace Talmud.ShmuelsWomanAndMinorForTheDoubtfulNazirite
open Catalog

def words : List String := ["מר", "זוטרא", "מתני", "לה", "להא", "שמעתא", "דשמואל", "אסיפא", "נזיר", "שהיה", "טמא", "בספק", "ומוחלט", "בספק", "אוכל", "בקדשים", "לאחר", "ששים", "יום", "ומגלח", "ד'", "תגלחות", "והא", "קעביד", "הקפה", "אמר", "שמואל", "באשה", "וקטן"]

abbrev mayEatSacred (day : Nat) : Bool := decide (60 < day)
abbrev roundingForbidden (male minor : Bool) : Bool := male && !minor

def inPassage (p : Person) : Bool :=
  if p = «mar-zutra» then decide ((words.drop 0).take 2 = ["מר", "זוטרא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 25).take 2 = ["אמר", "שמואל"]) else
  false

theorem textualCase  :
    (inPassage «mar-zutra» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 14).take 5 = ["אוכל", "בקדשים", "לאחר", "ששים", "יום"]) ∧
    (mayEatSacred 61 = true ∧ mayEatSacred 60 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    (inPassage «mar-zutra» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 25).take 4 = ["אמר", "שמואל", "באשה", "וקטן"]) ∧
    (roundingForbidden false m = false ∧ roundingForbidden true true = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.ShmuelsWomanAndMinorForTheDoubtfulNazirite
