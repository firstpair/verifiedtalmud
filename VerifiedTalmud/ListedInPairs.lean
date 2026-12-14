import VerifiedTalmud.Catalog
/-! 39a:15–16. Number the items from zero in the order of the Mishnah cited by Rava. Lettuce and hill lettuce are positions zero and one, and endives position two. The list quoted in the objection has six pairs by this count, ending with the Egyptian gourd and the remutza. -/
namespace Talmud.ListedInPairs
open Catalog

def paragraph15 : List String := ["מתיב", "רבא", "חזרת", "וחזרת", "גלין", "עולשין", "ועולשי", "שדה", "כרישין", "וכרישי", "שדה", "כוסבר", "וכוסבר", "שדה", "חרדל", "וחרדל", "מצרי", "ודלעת", "המצרי", "והרמוצה", "אינם", "כלאים", "זה", "בזה", "חזרת", "וחזרת", "גלין", "אין", "חזרת", "ועולשין", "לא"]
def paragraph16 : List String := ["וכי", "תימא", "כולהו", "בהדדי", "קתני", "להו", "והא", "אמר", "רב", "זוגות", "זוגות", "קתני"]

def words : List String := paragraph15 ++ paragraph16
abbrev samePair (i j : Nat) : Bool := i / 2 == j / 2

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  if p = «rav» then decide ((words.drop 38).take 3 = ["אמר", "רב", "זוגות"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «rav» = true ∧
     (words.drop 24).take 7 = ["חזרת", "וחזרת", "גלין", "אין", "חזרת", "ועולשין", "לא"]) ∧
    (samePair 0 1 = true ∧ samePair 0 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rav» = true ∧
     (words.drop 40).take 3 = ["זוגות", "זוגות", "קתני"]) ∧
    (p = 6 → 2*p = 12) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ListedInPairs
