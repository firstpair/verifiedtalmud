import VerifiedTalmud.Catalog
/-! 23a:12–13. Track the dispute about benefit during the seven days. The prohibition of eating remains outside this variable. Distinguish another person’s leaven from consecrated leaven even though they share the same outcome. -/
namespace Talmud.TwoReadingsOfPossessionInTheLeavenVerse
open Catalog

def paragraph12 : List String := ["והרי", "חמץ", "דרחמנא", "אמר", "לא", "יאכל", "חמץ", "ותניא", "ר'", "יוסי", "הגלילי", "אומר", "תמה", "על", "עצמך", "היאך", "חמץ", "אסור", "בהנאה", "כל", "שבעה", "שאני", "התם", "דאמר", "קרא", "(שמות", "יג,", "ז)", "ולא", "יראה", "לך", "שאור", "שלך", "יהא"]
def paragraph13 : List String := ["ורבנן", "שלך", "אי", "אתה", "רואה", "אבל", "אתה", "רואה", "של", "אחרים", "ושל", "גבוה", "ואידך", "תרי", "לך", "כתיבי"]

def words : List String := paragraph12 ++ paragraph13
inductive Owner where | self | other | sacred deriving DecidableEq
abbrev forbiddenSight (owner : Owner) := owner = .self
abbrev benefit (galilean : Bool) := galilean

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 9).take 2 = ["יוסי", "הגלילי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 9).take 12 = ["יוסי", "הגלילי", "אומר", "תמה", "על", "עצמך", "היאך", "חמץ", "אסור", "בהנאה", "כל", "שבעה"] ∧
     (words.drop 32).take 2 = ["שלך", "יהא"]) ∧
    (benefit true = true ∧ benefit false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (o : Owner) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 35).take 11 = ["שלך", "אי", "אתה", "רואה", "אבל", "אתה", "רואה", "של", "אחרים", "ושל", "גבוה"]) ∧
    (¬ forbiddenSight o ↔ o = .other ∨ o = .sacred) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.TwoReadingsOfPossessionInTheLeavenVerse
