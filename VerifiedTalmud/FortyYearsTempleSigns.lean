import VerifiedTalmud.Catalog
/-! 39b:5–7. Let c be the year the signs began and d the year of the destruction on one count. The explanation of the name Lebanon in the last paragraph is quoted, not modeled. Count the lot, the crimson strip and the western lamp as three signs and the doors rebuked by Rabban Yoḥanan ben Zakkai as one more. -/
namespace Talmud.FortyYearsTempleSigns
open Catalog

def paragraph5 : List String := ["ת\"ר", "ארבעים", "שנה", "קודם", "חורבן", "הבית", "לא", "היה", "גורל", "עולה", "בימין", "ולא", "היה", "לשון", "של", "זהורית", "מלבין", "ולא", "היה", "נר", "מערבי", "דולק"]
def paragraph6 : List String := ["והיו", "דלתות", "ההיכל", "נפתחות", "מאליהן", "עד", "שגער", "בהן", "רבן", "יוחנן", "בן", "זכאי", "אמר", "לו", "היכל", "היכל", "מפני", "מה", "אתה", "מבעית", "עצמך", "יודע", "אני", "בך", "שסופך", "עתיד", "ליחרב", "וכבר", "נתנבא", "עליך", "זכריה", "בן", "עדוא", "(זכריה", "יא,", "א)", "פתח", "לבנון", "דלתיך", "ותאכל", "אש", "בארזיך"]
def paragraph7 : List String := ["אמר", "רבי", "יצחק", "בן", "טבלאי", "למה", "נקרא", "שמו", "לבנון", "שמלבין", "עונותיהן", "של", "ישראל"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7


def inPassage (p : Person) : Bool :=
  if p = «rabban-yochanan-b-zakkai» then decide ((words.drop 31).take 3 = ["יוחנן", "בן", "זכאי"]) else
  if p = «zechariah» then decide ((words.drop 52).take 3 = ["זכריה", "בן", "עדוא"]) else
  false

theorem textualCase (c d : Nat) :
    (inPassage «rabban-yochanan-b-zakkai» = true ∧
     inPassage «zechariah» = true ∧
     (words.drop 1).take 5 = ["ארבעים", "שנה", "קודם", "חורבן", "הבית"] ∧
     (words.drop 73).take 4 = ["שמלבין", "עונותיהן", "של", "ישראל"]) ∧
    (d = c + 40 → d - c = 40) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (s : Nat) :
    (inPassage «rabban-yochanan-b-zakkai» = true ∧
     inPassage «zechariah» = true ∧
     (words.drop 6).take 16 = ["לא", "היה", "גורל", "עולה", "בימין", "ולא", "היה", "לשון", "של", "זהורית", "מלבין", "ולא", "היה", "נר", "מערבי", "דולק"] ∧
     (words.drop 22).take 5 = ["והיו", "דלתות", "ההיכל", "נפתחות", "מאליהן"]) ∧
    (s = 3 → s + 1 = 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.FortyYearsTempleSigns
