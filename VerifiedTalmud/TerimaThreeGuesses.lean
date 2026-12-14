import VerifiedTalmud.Catalog
/-! 38a:6–7. Number the sesame, safflower and grape-pit preparations from zero to two. A true flag marks beer and a false flag the crushed preparation. -/
namespace Talmud.TerimaThreeGuesses
open Catalog

def paragraph6 : List String := ["א\"ל", "ההוא", "מרבנן", "לרבא", "טרימא", "מהו", "לא", "הוה", "אדעתיה", "דרבא", "מאי", "קאמר", "ליה", "יתיב", "רבינא", "קמיה", "דרבא", "א\"ל", "דשומשמי", "קא", "אמרת", "או", "דקורטמי", "קא", "אמרת", "או", "דפורצני", "קא", "אמרת"]
def paragraph7 : List String := ["אדהכי", "והכי", "אסקיה", "רבא", "לדעתיה", "אמר", "ליה", "חשילתא", "ודאי", "קא", "אמרת", "ואדכרתן", "מלתא", "הא", "דאמר", "רב", "אסי", "האי", "תמרי", "של", "תרומה", "מותר", "לעשות", "מהן", "טרימא", "ואסור", "לעשות", "מהן", "שכר", "והלכתא", "תמרי", "ועבדינהו", "טרימא", "מברכין", "עלוייהו", "בורא", "פרי", "העץ", "מאי", "טעמא", "במלתייהו", "קיימי", "כדמעיקרא."]

def words : List String := paragraph6 ++ paragraph7
abbrev allowed (beer : Bool) := !beer

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 3).take 1 = ["לרבא"]) else
  if p = «rav-assi» then decide ((words.drop 44).take 2 = ["רב", "אסי"]) else
  false

theorem textualCase (c : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rav-assi» = true ∧
     (words.drop 18).take 11 = ["דשומשמי", "קא", "אמרת", "או", "דקורטמי", "קא", "אמרת", "או", "דפורצני", "קא", "אמרת"]) ∧
    (c < 3 → c = 0 ∨ c = 1 ∨ c = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (b : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-assi» = true ∧
     (words.drop 50).take 8 = ["מותר", "לעשות", "מהן", "טרימא", "ואסור", "לעשות", "מהן", "שכר"]) ∧
    (allowed b = true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.TerimaThreeGuesses
