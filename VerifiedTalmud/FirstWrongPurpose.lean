import VerifiedTalmud.Catalog
/-! 60a:2. Wrong purpose at the start. The reverse sequence is the question at the end of this paragraph. -/
namespace Talmud.FirstWrongPurpose
open Catalog

def words : List String := ["אמרי", "אהייא", "אי", "נימא", "אשלא", "לשמו", "ולשמו", "בין", "בעבודה", "אחת", "בין", "בשתי", "עבודות", "בין", "לר'", "מאיר", "בין", "לר'", "יוסי", "איפסיל", "ליה", "מקמייתא", "דהא", "לרבי", "יוסי", "נמי", "אף", "בגמר", "דבריו", "אדם", "נתפס", "אית", "ליה", "אלא", "אלשמו", "ושלא", "לשמו", "מאי"]

def firstDefect (p : Person) (separate firstWrong laterWrong : Bool) :=
  firstWrong || ((separate || decide (p = «rabbi-yose-b-chalafta»)) && laterWrong)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 14).take 2 = ["לר'", "מאיר"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 17).take 2 = ["לר'", "יוסי"]) else
  false

theorem agreement (separate later : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 7).take 6 = ["בין", "בעבודה", "אחת", "בין", "בשתי", "עבודות"] ∧
     (words.drop 19).take 3 = ["איפסיל", "ליה", "מקמייתא"]) ∧
    (firstDefect «rabbi-meir» separate true later = true ∧ firstDefect «rabbi-yose-b-chalafta» separate true later = true) := by
  refine ⟨by decide, ?_⟩
  cases separate <;> cases later <;> decide

theorem correction (s : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 4).take 3 = ["אשלא", "לשמו", "ולשמו"] ∧
     (words.drop 26).take 5 = ["אף", "בגמר", "דבריו", "אדם", "נתפס"]) ∧
    (firstDefect «rabbi-meir» s true false = firstDefect «rabbi-yose-b-chalafta» s true false ∧ firstDefect «rabbi-yose-b-chalafta» s true false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.FirstWrongPurpose
