import VerifiedTalmud.Catalog
/-! 80b:5–6. Something felt as affliction now. The flags record affliction felt at once and affliction felt only later, as in going unbathed. For vows even affliction felt later counts. -/
namespace Talmud.BathingAndAffliction
open Catalog

def paragraph5 : List String := ["ואמרו", "רבנן", "רחיצה", "אית", "בה", "ענוי", "נפש", "כי", "לא", "רחצה", "ורמינהי", "אע\"פ", "שאסור", "בכולן", "אין", "ענוש", "כרת", "אלא", "באוכל", "ושותה", "ועושה", "מלאכה", "בלבד", "ואי", "אמרת", "כי", "לא", "רחצה", "איכא", "ענוי", "ביום", "הכיפורים", "כי", "רחץ", "ליחייב", "כרת"]
def paragraph6 : List String := ["אמר", "רבא", "מענינא", "דקרא", "גבי", "יום", "הכיפורים", "דכתיב", "(ויקרא", "טז,", "כט)", "תענו", "את", "נפשותיכם", "מילתא", "דידע", "עינויא", "השתא", "רחיצה", "לא", "ידע", "עינויא", "השתא", "גבי", "נדרים", "דכתיב", "(במדבר", "ל,", "יד)", "כל", "נדר", "וכל", "שבועת", "אסר", "לענות", "נפש", "מילתא", "דאתיא", "ליה", "לידי", "ענוי", "וכי", "לא", "רחצה", "אתיא", "לידי", "ענוי"]

def words : List String := paragraph5 ++ paragraph6
abbrev afflictionForVow (afflictsNow afflictsLater : Bool) := afflictsNow || afflictsLater
abbrev afflictionForFast (afflictsNow : Bool) := afflictsNow

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 36).take 3 = ["אמר", "רבא", "מענינא"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 50).take 4 = ["מילתא", "דידע", "עינויא", "השתא"]) ∧
    (afflictionForFast false = false ∧ afflictionForVow false true = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (n : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 65).take 7 = ["כל", "נדר", "וכל", "שבועת", "אסר", "לענות", "נפש"]) ∧
    (afflictionForVow n true = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.BathingAndAffliction
