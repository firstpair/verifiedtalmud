import VerifiedTalmud.Catalog
/-! 40b:2. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.TwoAttemptsAtInference
open Catalog

def words : List String := ["אמר", "ליה", "רבא", "בר", "משרשיא", "לרבא", "האי", "תנא", "מעיקרא", "אמר", "ללמדו", "ממצורע", "אי", "אפשר", "שאין", "דנין", "קל", "מחמור", "להחמיר", "עליו", "והדר", "אמר", "נילף", "מדינא", "ומדינא", "נמי", "לא", "יליף"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rava» then atWords ["לרבא"] else
  []

theorem premise :
    witness «rava» = [5] ∧
    atWords ["רבא", "בר", "משרשיא", "לרבא"] = [2] ∧
    atWords ["שאין", "דנין", "קל", "מחמור", "להחמיר", "עליו"] = [14] := by decide

theorem analysis :
    witness «rava» = [5] ∧
    atWords ["מעיקרא", "אמר"] = [8] ∧
    atWords ["והדר", "אמר", "נילף", "מדינא", "ומדינא", "נמי", "לא", "יליף"] = [20] := by decide

end Talmud.TwoAttemptsAtInference
