import VerifiedTalmud.Catalog
/-! 12b:4–5. The flags mark the third year and the second tithe. First tithe and the poor man’s tithe are given; second tithe lapses. Rabbi Yehuda keeps the first tithe from “the Levite shall come”. The flags mark the comparison to an inheritance and the third year. As an inheritance has no break, first tithe has none. Rabbi Eliezer ben Yaakov is not linked: the catalog has two entries for the name and the text does not settle which. -/
namespace Talmud.FirstTitheLikeAnInheritance
open Catalog

def paragraph4 : List String := ["(תניא", "אידך)", "כי", "תכלה", "לעשר", "וגו'", "שנה", "שאין", "בה", "אלא", "מעשר", "אחד", "הא", "כיצד", "מעשר", "ראשון", "ומעשר", "עני", "ומעשר", "שני", "יבטל", "יכול", "אף", "מעשר", "ראשון", "נמי", "יבטל", "ת\"ל", "(דברים", "יד,", "כט)", "ובא", "הלוי", "כל", "זמן", "שבא", "תן", "לו", "דברי", "ר'", "יהודה"]
def paragraph5 : List String := ["רבי", "אליעזר", "בן", "יעקב", "אומר", "אינו", "צריך", "הרי", "הוא", "אומר", "ואל", "הלוים", "תדבר", "ואמרת", "אליהם", "כי", "תקחו", "מאת", "בני", "ישראל", "את", "המעשר", "אשר", "נתתי", "לכם", "מאתם", "בנחלתכם", "הקישו", "הכתוב", "לנחלה", "מה", "נחלה", "אין", "לה", "הפסק", "אף", "מעשר", "ראשון", "אין", "לו", "הפסק:"]

def words : List String := paragraph4 ++ paragraph5
abbrev givenInThirdYear (thirdYear secondTithe : Bool) := !(thirdYear && secondTithe)
abbrev interrupted (likeInheritance thirdYear : Bool) := !likeInheritance && thirdYear

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 40).take 1 = ["יהודה"]) else
  false

theorem textualCase (s t : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 14).take 7 = ["מעשר", "ראשון", "ומעשר", "עני", "ומעשר", "שני", "יבטל"]) ∧
    (givenInThirdYear true true = false ∧ givenInThirdYear false s = true ∧ givenInThirdYear t false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases t <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 68).take 3 = ["הקישו", "הכתוב", "לנחלה"]) ∧
    (interrupted true t = false ∧ interrupted false true = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.FirstTitheLikeAnInheritance
