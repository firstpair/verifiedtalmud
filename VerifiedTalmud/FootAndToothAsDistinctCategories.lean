import VerifiedTalmud.Catalog
/-! 4a:7–8. The flags record that the damage is common and that the animal benefits from it. Foot damage is common without benefit; tooth damage gives benefit and is not common. The first flag records a category named explicitly; the second one derived from the clause about damage done by the one who causes it. -/
namespace Talmud.FootAndToothAsDistinctCategories
open Catalog

def paragraph7 : List String := ["אלא", "אמר", "רבא", "תנא", "שור", "לרגלו", "ומבעה", "לשינו", "וה\"ק", "לא", "ראי", "הרגל", "שהזיקה", "מצוי", "כראי", "השן", "שאין", "הזיקה", "מצוי", "ולא", "ראי", "השן", "שיש", "הנאה", "להזיקו", "כראי", "הרגל", "שאין", "הנאה", "להזיקו"]
def paragraph8 : List String := ["וקרן", "מאי", "שייריה", "כשהזיק", "חב", "המזיק", "לאתויי", "קרן"]

def words : List String := paragraph7 ++ paragraph8
abbrev footLike (common benefit : Bool) := common && !benefit
abbrev toothLike (common benefit : Bool) := !common && benefit
abbrev covered (named derived : Bool) := named || derived

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 4 = ["אלא", "אמר", "רבא", "תנא"]) else
  false

theorem textualCase (c b : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 9).take 7 = ["לא", "ראי", "הרגל", "שהזיקה", "מצוי", "כראי", "השן"]) ∧
    (footLike c b = true → toothLike c b = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases b <;> decide

theorem consequence (n : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 30).take 3 = ["וקרן", "מאי", "שייריה"]) ∧
    (covered n true = true ∧ covered false false = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.FootAndToothAsDistinctCategories
