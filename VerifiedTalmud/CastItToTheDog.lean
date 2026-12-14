import VerifiedTalmud.Catalog
/-! 21b:10–11. The first flag marks Rabbi Meir’s reading that both sale and gift are permitted to both convert and gentile, the second that a verse was needed to permit benefit from a carcass. By his reading the verse’s permission shows that other prohibitions forbid benefit. The flags mark the inference from the carcass verse and from “cast it to the dog”. For Rabbi Yehuda the carcass verse comes for its plain sense, and the ban is learned from the dog verse instead. -/
namespace Talmud.CastItToTheDog
open Catalog

def paragraph10 : List String := ["בשלמא", "לר'", "מאיר", "דאמר", "אחד", "גר", "ואחד", "נכרי", "בין", "במכירה", "בין", "בנתינה", "מדאיצטריך", "קרא", "למישרא", "נבילה", "בהנאה", "הא", "כל", "איסורין", "שבתורה", "אסורין", "בין", "באכילה", "בין", "בהנאה"]
def paragraph11 : List String := ["אלא", "לרבי", "יהודה", "דאמר", "לדברים", "ככתבן", "הוא", "דאתא", "הא", "כל", "איסורים", "שבתורה", "מנא", "ליה", "דאסורין", "בהנאה", "נפקא", "ליה", "(שמות", "כב,", "ל)", "מלכלב", "תשליכון", "אותו"]

def words : List String := paragraph10 ++ paragraph11
abbrev benefitBanFromCarcassVerse (meirReading verseNeeded : Bool) := meirReading && verseNeeded
abbrev benefitBanKnown (fromCarcass fromDogVerse : Bool) := fromCarcass || fromDogVerse

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 1).take 2 = ["לר'", "מאיר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 27).take 2 = ["לרבי", "יהודה"]) else
  false

theorem textualCase (v m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 12).take 5 = ["מדאיצטריך", "קרא", "למישרא", "נבילה", "בהנאה"]) ∧
    (benefitBanFromCarcassVerse true true = true ∧ benefitBanFromCarcassVerse false v = false ∧ benefitBanFromCarcassVerse m false = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases m <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 47).take 3 = ["מלכלב", "תשליכון", "אותו"]) ∧
    (benefitBanKnown false true = true ∧ benefitBanKnown false false = false ∧ benefitBanKnown true d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.CastItToTheDog
