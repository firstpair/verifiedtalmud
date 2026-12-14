import VerifiedTalmud.Catalog
/-! 3a:4–5. The first flag says the doubled word, a man a man, amplifies the law to a day-old infant. He does not read the doubled word as an amplification. The second flag is the verse male or female, which covers young and old. -/
namespace Talmud.DayOldInfantAndZiva
open Catalog

def paragraph4 : List String := ["הכל", "מטמאין", "בזיבה", "לאתויי", "מאי", "לאתויי", "תינוק", "בן", "יומו", "דתניא", "איש", "מה", "ת\"ל", "(ויקרא", "טו,", "ב)", "איש", "איש", "לרבות", "תינוק", "בן", "יום", "אחד", "שמטמא", "בזיבה", "דברי", "רבי", "יהודה"]
def paragraph5 : List String := ["רבי", "ישמעאל", "בנו", "של", "רבי", "יוחנן", "בן", "ברוקה", "אומר", "אינו", "צריך", "הרי", "הוא", "אומר", "(ויקרא", "טו,", "לג)", "והזב", "את", "זובו", "לזכר", "ולנקבה", "לזכר", "כל", "שהוא", "זכר", "בין", "קטן", "בין", "גדול", "לנקבה", "כל", "שהיא", "נקבה", "בין", "קטנה", "בין", "גדולה", "אם", "כן", "מה", "תלמוד", "לומר", "איש", "איש", "דברה", "תורה", "כלשון", "בני", "אדם"]

def words : List String := paragraph4 ++ paragraph5
abbrev infantIncluded (doubledWordAmplifies maleFemaleVerse : Bool) := doubledWordAmplifies || maleFemaleVerse

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 25).take 3 = ["דברי", "רבי", "יהודה"]) else
  if p = «rabbi-yishmael-b-yohanan-b-berokah» then decide ((words.drop 28).take 8 = ["רבי", "ישמעאל", "בנו", "של", "רבי", "יוחנן", "בן", "ברוקה"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yishmael-b-yohanan-b-berokah» = true ∧
     (words.drop 16).take 9 = ["איש", "איש", "לרבות", "תינוק", "בן", "יום", "אחד", "שמטמא", "בזיבה"]) ∧
    (infantIncluded true v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (v : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yishmael-b-yohanan-b-berokah» = true ∧
     (words.drop 50).take 8 = ["לזכר", "כל", "שהוא", "זכר", "בין", "קטן", "בין", "גדול"]) ∧
    (infantIncluded false v = true ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.DayOldInfantAndZiva
