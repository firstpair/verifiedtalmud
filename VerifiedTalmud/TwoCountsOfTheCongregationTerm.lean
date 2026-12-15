import VerifiedTalmud.Catalog
/-! 5a:16. The two spellings differ by the prefixed definite article. Meir does not derive an extra rule from that variation. The same three-word restriction to the court closes each side of the comparison. -/
namespace Talmud.TwoCountsOfTheCongregationTerm
open Catalog

def words : List String := ["ור\"מ", "קהל", "הקהל", "לא", "דריש", "הלכך", "תרי", "קהלי", "כתיבי", "מיבעי", "ליה", "לנאמר", "למטה", "קהל", "ונאמר", "למעלה", "קהל", "מה", "להלן", "ב\"ד", "ולא", "צבור", "אף", "כאן", "ב\"ד", "ולא", "צבור"]

abbrev reference := ["ב\"ד","ולא","צבור"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 0).take 1 = ["ור\"מ"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 1).take 4 = ["קהל", "הקהל", "לא", "דריש"] ∧
     (words.drop 6).take 3 = ["תרי", "קהלי", "כתיבי"]) ∧
    (words[1]?.map (fun w => "ה" ++ w) = words[2]?) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 17).take 10 = ["מה", "להלן", "ב\"ד", "ולא", "צבור", "אף", "כאן", "ב\"ד", "ולא", "צבור"]) ∧
    (words.reverse.take 3 = reference.reverse ∧ (words.reverse.drop 5).take 3 = reference.reverse) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoCountsOfTheCongregationTerm
