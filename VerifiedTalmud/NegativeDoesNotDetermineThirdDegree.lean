import VerifiedTalmud.Catalog
/-! 34b:8. For one who ate third-degree ordinary food prepared to teruma standards, allow three possible assessments in respect of teruma. Two avoid the second degree but disagree about permission. If the negative wording only mirrors the positive one for sacred food, it need not assert a third degree. Ulla’s disqualification selects it from the remaining alternatives. -/
namespace Talmud.NegativeDoesNotDetermineThirdDegree
open Catalog

def words : List String := ["אי", "מההיא", "הוה", "אמינא", "לא", "שני", "הוי", "ולא", "שלישי", "הוי", "ואיידי", "דאמר", "שני", "בקדש", "אמר", "נמי", "אין", "שני", "בתרומה", "קמ\"ל"]

def context34bp6 : List String := ["אמר", "עולא", "האוכל", "שלישי", "של", "חולין", "שנעשו", "על", "טהרת", "תרומה", "נפסל", "גופו", "מלאכול", "בתרומה"]
def context34bp7 : List String := ["מאי", "קמ\"ל", "תנינא", "שלישי", "שני", "לקדש", "ואין", "שני", "לתרומה", "בחולין", "שנעשו", "על", "טהרת", "תרומה", "שני", "הוא", "דלא", "הוי", "הא", "שלישי", "הוי"]
inductive Grade where
  | second | third | clear
  deriving DecidableEq
def allowed (g : Grade) := g == .clear
def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((context34bp6.drop 0).take 2 = ["אמר", "עולא"]) else
  false

theorem textualCase  :
    ((words.drop 4).take 6 = ["לא", "שני", "הוי", "ולא", "שלישי", "הוי"]) ∧
    (((context34bp7.drop 4).take 5 = ["שני", "לקדש", "ואין", "שני", "לתרומה"]) ∧ (Grade.third ≠ .second ∧ Grade.clear ≠ .second ∧ allowed .third ≠ allowed .clear)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (g : Grade) :
    (inPassage «ulla» = true ∧
     (words.drop 10).take 10 = ["ואיידי", "דאמר", "שני", "בקדש", "אמר", "נמי", "אין", "שני", "בתרומה", "קמ\"ל"]) ∧
    (((context34bp6.drop 10).take 4 = ["נפסל", "גופו", "מלאכול", "בתרומה"] ∧ (context34bp7.drop 4).take 5 = ["שני", "לקדש", "ואין", "שני", "לתרומה"]) ∧ ((g ≠ .second ∧ allowed g = false) ↔ g = .third)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.NegativeDoesNotDetermineThirdDegree
