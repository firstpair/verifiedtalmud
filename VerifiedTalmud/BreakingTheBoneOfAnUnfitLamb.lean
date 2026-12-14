import VerifiedTalmud.Catalog
/-! 83a:8–10. Yes; the first flag marks a time of validity. Rabbi Yaakov of the baraita is taken as Rabbi Yaakov ben Korshai. Rabbi Shimon, cited by abbreviation, is not named. The prohibition does not apply. -/
namespace Talmud.BreakingTheBoneOfAnUnfitLamb
open Catalog

def paragraph8 : List String := ["אמרי", "לא", "לעולם", "אימא", "לך", "שימוש", "נותר", "לאו", "מילתא", "וקסבר", "בו", "בכשר", "ואפי'", "בפסול"]
def paragraph9 : List String := ["אפי'", "בפסול", "ס\"ד", "והא", "תנן", "אבל", "המותיר", "בטהור", "והשובר", "בטמא", "אינו", "סופג", "את", "הארבעים", "לא", "קשיא", "כאן", "שהיתה", "לו", "שעת", "הכושר", "כאן", "שלא", "היתה", "לו", "שעת", "הכושר"]
def paragraph10 : List String := ["ומאן", "תנא", "דשני", "ליה", "בין", "שהיתה", "לו", "שעת", "הכושר", "ללא", "היתה", "לו", "שעת", "הכושר", "רבי", "יעקב", "היא", "דתניא", "(שמות", "יב,", "מו)", "ועצם", "לא", "תשברו", "בו", "בו", "בכשר", "ולא", "בפסול", "רבי", "יעקב", "אומר", "היתה", "לו", "שעת", "הכושר", "ונפסל", "יש", "בו", "משום", "שבירת", "העצם", "לא", "היתה", "לו", "שעת", "הכושר", "אין", "בו", "משום", "שבירת", "העצם", "ר\"ש", "אומר", "אחד", "זה", "ואחד", "זה", "אין", "בו", "משום", "שבירת", "העצם"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev boneBreakingCounts (everValid nowUnfit : Bool) := everValid || !nowUnfit

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yaakov-b-qorshai» then decide ((words.drop 71).take 3 = ["יעקב", "אומר", "היתה"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rabbi-yaakov-b-qorshai» = true ∧
     (words.drop 73).take 10 = ["היתה", "לו", "שעת", "הכושר", "ונפסל", "יש", "בו", "משום", "שבירת", "העצם"]) ∧
    (boneBreakingCounts true u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (n : Bool) :
    (inPassage «rabbi-yaakov-b-qorshai» = true ∧
     (words.drop 83).take 10 = ["לא", "היתה", "לו", "שעת", "הכושר", "אין", "בו", "משום", "שבירת", "העצם"]) ∧
    (boneBreakingCounts false true = false ∧ boneBreakingCounts false n = !n) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.BreakingTheBoneOfAnUnfitLamb
