import VerifiedTalmud.Catalog
/-! 10b:7. They were years of famine; once Rabbi had them bathed and fed, blood was found. The first flag marks being well fed, the second virginity. Go and acquire your purchase: she was a virgin, and the blood appeared once she was well fed. -/
namespace Talmud.NoBloodInTheYearsOfFamine
open Catalog

def words : List String := ["ההוא", "דאתא", "לקמיה", "דרבי", "אמר", "ליה", "רבי", "בעלתי", "ולא", "מצאתי", "דם", "אמרה", "לו", "רבי", "עדיין", "בתולה", "הייתי", "ושני", "בצורת", "הוה", "ראה", "רבי", "שפניהם", "שחורים", "צוה", "עליהן", "והכניסום", "למרחץ", "והאכילום", "והשקום", "והכניסום", "לחדר", "בעל", "ומצא", "דם", "אמר", "לו", "לך", "זכה", "במקחך", "קרי", "רבי", "עליהם", "(איכה", "ד,", "ח)", "צפד", "עורם", "על", "עצמם", "יבש", "היה", "כעץ:"]

abbrev bloodFound (wellFed virgin : Bool) := wellFed && virgin

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 2).take 2 = ["לקמיה", "דרבי"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 17).take 3 = ["ושני", "בצורת", "הוה"]) ∧
    (bloodFound false v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (v : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 37).take 3 = ["לך", "זכה", "במקחך"]) ∧
    (bloodFound true v = v) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.NoBloodInTheYearsOfFamine
