import VerifiedTalmud.Catalog
/-! 66b:16–17. The number codes the status: 0 follows the father, 1 mamzer, 2 like the mother. With betrothal possible to others only the child is a mamzer; with betrothal to no one, as a maidservant or gentile, the child is like her. Wherever betrothal takes effect and there is no transgression the child follows the male, whatever her status with others. The questioner, Rabbi Shimon, is left unnamed because the plain name does not settle which Rabbi Shimon he is. -/
namespace Talmud.WhereThereIsBetrothalAndNoTransgression
open Catalog

def paragraph16 : List String := ["וכל", "מי", "שאין", "לה", "עליו", "קידושין", "אבל", "יש", "לה", "על", "אחרים", "קידושין", "הולד", "ממזר", "ואיזה", "זה", "זה", "הבא", "על", "אחת", "מכל", "העריות", "שבתורה", "וכל", "מי", "שאין", "לה", "לא", "עליו", "ולא", "על", "אחרים", "קידושין", "הולד", "כמותה", "ואיזה", "זה", "זה", "ולד", "שפחה", "ונכרית"]
def paragraph17 : List String := ["גמ׳", "כל", "מקום", "שיש", "קידושין", "אמר", "ליה", "רבי", "שמעון", "לרבי", "יוחנן", "כללא", "הוא", "דכל", "מקום", "שיש", "קידושין", "ואין", "עבירה", "הולד", "הולך", "אחר", "הזכר", "הרי"]

def words : List String := paragraph16 ++ paragraph17
abbrev childStatus (betrothalWithHim betrothalWithOthers : Bool) : Nat := if betrothalWithHim then 0 else if betrothalWithOthers then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 50).take 2 = ["לרבי", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 12).take 10 = ["הולד", "ממזר", "ואיזה", "זה", "זה", "הבא", "על", "אחת", "מכל", "העריות"]) ∧
    (childStatus false true = 1 ∧ childStatus false false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 52).take 12 = ["כללא", "הוא", "דכל", "מקום", "שיש", "קידושין", "ואין", "עבירה", "הולד", "הולך", "אחר", "הזכר"]) ∧
    (childStatus true o = 0) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.WhereThereIsBetrothalAndNoTransgression
