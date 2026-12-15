import VerifiedTalmud.Catalog
/-! 63b:11–12. The flags mark that he is expert in the birds and that he knows their names. He is believed with both. Plain Rabbi Yitzḥak, who reports the tradition, is the catalog’s Rabbi Yitzḥak. The flags mark that the teacher was a hunter and that the hunter learned the birds’ names from him. The names requirement fits a hunter-teacher well, which is the Gemara’s point. -/
namespace Talmud.HuntersTraditionOnKosherBirds
open Catalog

def paragraph11 : List String := ["א\"ר", "יצחק", "עוף", "טהור", "נאכל", "במסורת", "נאמן", "הצייד", "לומר", "עוף", "זה", "טהור", "מסר", "לי", "רבי", "א\"ר", "יוחנן", "והוא", "שבקי", "בהן", "ובשמותיהן"]
def paragraph12 : List String := ["בעי", "ר'", "זירא", "רבו", "חכם", "או", "רבו", "צייד", "ת\"ש", "דא\"ר", "יוחנן", "והוא", "שבקי", "בהן", "ובשמותיהן", "אי", "אמרת", "בשלמא", "רבו", "צייד", "שפיר", "אלא", "אי", "אמרת", "רבו", "חכם", "בשלמא", "שמייהו", "גמיר", "להו", "אלא", "אינהו", "מי", "ידע", "להו", "אלא", "לאו", "ש\"מ", "רבו", "צייד", "ש\"מ"]

def words : List String := paragraph11 ++ paragraph12
abbrev hunterBelieved (expertInBirds knowsNames : Bool) : Bool := expertInBirds && knowsNames
abbrev namesFitHunterTeacher (teacherIsHunter learnedNames : Bool) : Bool := teacherIsHunter && learnedNames

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 1).take 1 = ["יצחק"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 16).take 1 = ["יוחנן"]) else
  if p = «rav-zera» then decide ((words.drop 23).take 1 = ["זירא"]) else
  false

theorem textualCase (e n : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 17).take 4 = ["והוא", "שבקי", "בהן", "ובשמותיהן"]) ∧
    (hunterBelieved e n = true ↔ e = true ∧ n = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases n <;> decide

theorem consequence (t l : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 24).take 5 = ["רבו", "חכם", "או", "רבו", "צייד"]) ∧
    (namesFitHunterTeacher t l = true ↔ t = true ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases l <;> decide

end Talmud.HuntersTraditionOnKosherBirds
