import VerifiedTalmud.Catalog
/-! 20a:9–11. The first flag marks praise of the idolater herself, the second a blessing addressed to the Creator. Praise of the person alone is forbidden. He gave thanks to God, as one who sees beautiful creatures blesses Him who made such in His world; praise of the Creator is permitted. -/
namespace Talmud.PraisingTheCreatorNotTheIdolater
open Catalog

def paragraph9 : List String := ["ד\"א", "לא", "תחנם", "לא", "תתן", "להם", "חן:", "מסייע", "ליה", "לרב", "דאמר", "רב", "אסור", "לאדם", "שיאמר", "כמה", "נאה", "עובדת", "כוכבים", "זו"]
def paragraph10 : List String := ["מיתיבי", "מעשה", "ברשב\"ג", "שהיה", "על", "גבי", "מעלה", "בהר", "הבית", "וראה", "עובדת", "כוכבים", "אחת", "נאה", "ביותר", "אמר", "(תהלים", "קד,", "כד)", "מה", "רבו", "מעשיך", "ה'", "ואף", "ר\"ע", "ראה", "אשת", "טורנוסרופוס", "הרשע", "רק", "שחק", "ובכה", "רק", "שהיתה", "באה", "מטיפה", "סרוחה", "שחק", "דעתידה", "דמגיירא", "ונסיב", "לה", "בכה", "דהאי", "שופרא", "בלי", "עפרא"]
def paragraph11 : List String := ["ורב", "אודויי", "הוא", "דקא", "מודה", "דאמר", "מר", "הרואה", "בריות", "טובות", "אומר", "ברוך", "שככה", "ברא", "בעולמו"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev permittedSaying (praisesPerson praisesCreator : Bool) : Bool := praisesCreator || !praisesPerson

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 10).take 3 = ["דאמר", "רב", "אסור"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 12).take 8 = ["אסור", "לאדם", "שיאמר", "כמה", "נאה", "עובדת", "כוכבים", "זו"]) ∧
    (permittedSaying true false = false ∧ permittedSaying false c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 74).take 8 = ["הרואה", "בריות", "טובות", "אומר", "ברוך", "שככה", "ברא", "בעולמו"]) ∧
    (permittedSaying p true = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.PraisingTheCreatorNotTheIdolater
