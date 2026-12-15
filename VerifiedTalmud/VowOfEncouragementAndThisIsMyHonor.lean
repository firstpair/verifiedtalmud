import VerifiedTalmud.Catalog
/-! 24a:1–3. When the vow was for the recipient’s honor and he says “this is my honor”, it is dissolved without a Sage; the flags mark a vow for his honor and the recipient’s statement. Rabbi Eliezer ben Ya’akov is left unnamed, since the catalog has two identical entries for him. The vower said: I am not a dog, that I should benefit from you while you do not benefit from me; that makes it a real vow and not encouragement. The flag marks that claim. -/
namespace Talmud.VowOfEncouragementAndThisIsMyHonor
open Catalog

def paragraph1 : List String := ["קונם", "שאיני", "נהנה", "לך", "אם", "אי", "אתה", "נוטל", "לבנך", "כור", "של", "חיטין", "ושתי", "חביות", "של", "יין", "הרי", "זה", "יכול", "להתיר", "את", "נדרו", "שלא", "על", "פי", "חכם", "שיכול", "לומר", "לו", "כלום", "אמרת", "אלא", "בשביל", "כבודי", "זה", "הוא", "כבודי"]
def paragraph2 : List String := ["טעמא", "דאמר", "זה", "הוא", "כבודי", "הא", "לאו", "הכי", "נדר", "הוא", "מני", "אי", "רבי", "אליעזר", "בן", "יעקב", "נדרי", "זירוזין", "הוי", "אלא", "שמע", "מינה", "פליגי", "רבנן", "עליה"]
def paragraph3 : List String := ["לעולם", "רבי", "אליעזר", "בן", "יעקב", "היא", "ומודה", "רבי", "אליעזר", "בן", "יעקב", "בהאי", "דנדרא", "הוי", "דאמר", "ליה", "לא", "כלבא", "אנא", "דמיתהנינא", "מינך", "ולא", "מיתהנית", "מינאי"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev dissolvable (forHisHonor saidThisIsMyHonor : Bool) : Bool := forHisHonor && saidThisIsMyHonor
abbrev stillVow (dogInsult : Bool) : Bool := dogInsult

theorem textualCase (h : Bool) :
    ((words.drop 34).take 3 = ["זה", "הוא", "כבודי"]) ∧
    (dissolvable true true = true ∧ dissolvable h false = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (d : Bool) :
    ((words.drop 78).take 3 = ["לא", "כלבא", "אנא"]) ∧
    (stillVow true = true ∧ stillVow d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.VowOfEncouragementAndThisIsMyHonor
