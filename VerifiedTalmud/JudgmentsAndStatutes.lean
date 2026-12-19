import VerifiedTalmud.Catalog
/-! 67b:8–9. Logical. Satan objects. -/
namespace Talmud.JudgmentsAndStatutes
open Catalog

def paragraph8 : List String := ["ת\"ר", "(ויקרא", "יח,", "ד)", "את", "משפטי", "תעשו", "דברים", "שאלמלא", "(לא)", "נכתבו", "דין", "הוא", "שיכתבו", "ואלו", "הן", "עבודת", "כוכבים", "וגלוי", "עריות", "ושפיכות", "דמים", "וגזל", "וברכת", "השם"]
def paragraph9 : List String := ["את", "חוקותי", "תשמרו", "דברים", "שהשטן", "משיב", "עליהן", "ואלו", "הן", "אכילת", "חזיר", "ולבישת", "שעטנז", "וחליצת", "יבמה", "וטהרת", "מצורע", "ושעיר", "המשתלח", "ושמא", "תאמר", "מעשה", "תוהו", "הם", "ת\"ל", "(ויקרא", "יח,", "ל)", "אני", "ה'", "אני", "ה'", "חקקתיו", "ואין", "לך", "רשות", "להרהר", "בהן"]

def words : List String := paragraph8 ++ paragraph9
abbrev statutes4874 : Bool := true

theorem textualCase  :
    ((words.drop 7).take 7 = ["דברים", "שאלמלא", "(לא)", "נכתבו", "דין", "הוא", "שיכתבו"]) ∧
    (statutes4874 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 28).take 4 = ["דברים", "שהשטן", "משיב", "עליהן"]) ∧
    (statutes4874 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JudgmentsAndStatutes
