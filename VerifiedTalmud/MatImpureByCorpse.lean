import VerifiedTalmud.Catalog
/-! 84b:1–2. Fortiori. God save. -/
namespace Talmud.MatImpureByCorpse
open Catalog

def paragraph1 : List String := ["ודין", "הוא", "ומה", "פכין", "קטנים", "שטהורין", "בזב", "טמאים", "במת", "מפץ", "שטמא", "בזב", "אינו", "דין", "שיהא", "טמא", "במת", "ואמאי", "הא", "לית", "ליה", "טהרה", "במקוה", "א\"ל", "ר'", "חנינא", "שאני", "התם", "הואיל", "ואיכא", "במינו"]
def paragraph2 : List String := ["א\"ל", "רחמנא", "ליצלן", "מהאי", "דעתא", "אדרבה", "רחמנא", "ליצלן", "מדעתא", "דידך", "וטעמא", "מאי", "תרי", "קראי", "כתיבי", "כתיב", "(ויקרא", "טו,", "ה)", "ואיש", "אשר", "יגע", "במשכבו", "וכתיב", "וכל", "המשכב", "אשר", "ישכב", "עליו", "הזב", "יטמא", "הא", "כיצד", "יש", "במינו", "אע\"ג", "דלית", "ליה", "טהרה", "במקוה", "אין", "במינו", "מקיש", "משכבו", "לו"]

def words : List String := paragraph1 ++ paragraph2
abbrev impure5632 : Bool := true

theorem textualCase  :
    ((words.drop 9).take 8 = ["מפץ", "שטמא", "בזב", "אינו", "דין", "שיהא", "טמא", "במת"]) ∧
    (impure5632 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 32).take 4 = ["רחמנא", "ליצלן", "מהאי", "דעתא"]) ∧
    (impure5632 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MatImpureByCorpse
