import VerifiedTalmud.Catalog
/-! 44a:4–5. From the doubled “a man, a man”; the flags mark that reading and the reading from “male or female”. From “male or female”, which covers any male, adult or child; the doubled word is the Torah’s ordinary idiom. -/
namespace Talmud.OneDayOldZav
open Catalog

def paragraph4 : List String := ["תינוק", "בן", "יום", "אחד", "כו'", "מנא", "הני", "מילי", "דת\"ר", "(ויקרא", "טו,", "ב)", "איש", "איש", "מה", "ת\"ל", "איש", "איש", "לרבות", "בן", "יום", "אחד", "שמטמא", "בזיבה", "דברי", "רבי", "יהודה"]
def paragraph5 : List String := ["רבי", "ישמעאל", "בנו", "של", "רבי", "יוחנן", "בן", "ברוקא", "אומר", "אינו", "צריך", "הרי", "הוא", "אומר", "(ויקרא", "טו,", "לג)", "והזב", "את", "זובו", "לזכר", "ולנקבה", "לזכר", "כל", "שהוא", "בין", "גדול", "בין", "קטן", "לנקבה", "כל", "שהיא", "בין", "גדולה", "בין", "קטנה", "אם", "כן", "מה", "ת\"ל", "איש", "איש", "דברה", "תורה", "כלשון", "בני", "אדם"]

def words : List String := paragraph4 ++ paragraph5
abbrev includesInfant (doubledWordReading maleOrFemaleReading : Bool) := doubledWordReading || maleOrFemaleReading

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 24).take 3 = ["דברי", "רבי", "יהודה"]) else
  if p = «rabbi-yishmael-b-yohanan-b-berokah» then decide ((words.drop 28).take 3 = ["ישמעאל", "בנו", "של"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yishmael-b-yohanan-b-berokah» = true ∧
     (words.drop 18).take 6 = ["לרבות", "בן", "יום", "אחד", "שמטמא", "בזיבה"]) ∧
    (includesInfant true m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yishmael-b-yohanan-b-berokah» = true ∧
     (words.drop 49).take 7 = ["לזכר", "כל", "שהוא", "בין", "גדול", "בין", "קטן"]) ∧
    (includesInfant d true = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.OneDayOldZav
