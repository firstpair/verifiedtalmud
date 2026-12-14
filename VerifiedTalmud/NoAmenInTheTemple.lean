import VerifiedTalmud.Catalog
/-! 16b:12–13. Amen is not answered in the Temple. The flags mark the Temple and the end of a blessing. After the blessing ending Redeemer of Israel they answered: Blessed be the name of His glorious kingdom forever and ever. -/
namespace Talmud.NoAmenInTheTemple
open Catalog

def paragraph12 : List String := ["אבל", "במקדש", "היו", "אומרים", "ברוך", "ה'", "אלהי", "ישראל", "מן", "העולם", "ועד", "העולם", "ברוך", "גואל", "ישראל", "ולא", "היו", "עונין", "אחריו", "אמן", "וכל", "כך", "למה", "לפי", "שאין", "עונין", "אמן", "במקדש", "ומנין", "שאין", "עונין", "אמן", "במקדש", "שנאמר", "קומו", "ברכו", "את", "ה'", "אלהיכם", "מן", "העולם", "ועד", "העולם", "ויברכו", "(את)", "שם", "כבודך", "ומרומם", "על", "כל", "ברכה", "ותהלה", "על", "כל", "ברכה", "וברכה", "תן", "לו", "תהלה:"]
def paragraph13 : List String := ["תנו", "רבנן", "על", "הראשונות", "הוא", "אומר", "ברוך", "ה'", "אלהי", "ישראל", "מן", "העולם", "ועד", "העולם", "ברוך", "גואל", "ישראל", "והן", "עונין", "אחריו", "ברוך", "שם", "כבוד", "מלכותו", "לעולם", "ועד", "וחזן", "הכנסת", "אומר", "תקעו", "כהנים", "תקעו", "וחוזר", "ואומר", "מי", "שענה", "את", "אברהם", "בהר", "המוריה", "הוא", "יענה", "אתכם", "וישמע", "בקול", "צעקתכם", "היום", "הזה", "(והן", "תוקעין", "ומריעין", "ותוקעין)", "ועל", "השניה", "הוא", "אומר", "ברוך", "ה'", "אלהי", "ישראל", "מן", "העולם", "ועד", "העולם", "ברוך", "זוכר", "הנשכחות", "והן", "עונין", "אחריו", "ברוך", "שם", "כבוד", "מלכותו", "לעולם", "ועד"]

def words : List String := paragraph12 ++ paragraph13
abbrev answersAmen (inTemple blessingEnds : Bool) := blessingEnds && !inTemple
abbrev answersBlessedName (inTemple blessingEnds : Bool) := blessingEnds && inTemple

theorem textualCase (e : Bool) :
    ((words.drop 23).take 5 = ["לפי", "שאין", "עונין", "אמן", "במקדש"]) ∧
    (answersAmen true e = false ∧ answersAmen false true = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e : Bool) :
    ((words.drop 76).take 9 = ["והן", "עונין", "אחריו", "ברוך", "שם", "כבוד", "מלכותו", "לעולם", "ועד"]) ∧
    (answersBlessedName true true = true ∧ answersBlessedName false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.NoAmenInTheTemple
