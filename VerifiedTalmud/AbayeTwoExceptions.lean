import VerifiedTalmud.Catalog
/-! 68a:1. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.AbayeTwoExceptions
open Catalog

def words : List String := ["אפילו", "נדה", "נמי", "אלמה", "אמר", "אביי", "הכל", "מודים", "בבא", "על", "הנדה", "ועל", "הסוטה", "שאין", "הולד", "ממזר", "אמר", "חזקיה", "אמר", "קרא", "(ויקרא", "טו,", "כד)", "ותהי", "נדתה", "עליו", "אפילו", "בשעת", "נדתה", "תהא", "בה", "הויה"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «abaye» then atWords ["אמר", "אביי"] else
  []

theorem premise :
    witness «abaye» = [4] ∧
    atWords ["הכל", "מודים"] = [6] ∧
    atWords ["על", "הנדה", "ועל", "הסוטה", "שאין", "הולד", "ממזר"] = [9] := by decide

theorem analysis :
    witness «abaye» = [4] ∧
    atWords ["אפילו", "נדה", "נמי"] = [0] ∧
    atWords ["ותהי", "נדתה", "עליו"] = [23] ∧
    atWords ["אפילו", "בשעת", "נדתה", "תהא", "בה", "הויה"] = [26] := by decide

end Talmud.AbayeTwoExceptions
