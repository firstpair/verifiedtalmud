import VerifiedTalmud.Catalog
/-! 17b:11–12. The flags mark examination on the fingernail, on the flesh and on the three sides. Rav Kahana, who agrees, is not linked, since the catalog lists several of that name. Rav Yeimar drops the three sides, citing Shmuel’s ruling, reported by Rabbi Zeira, that the place of slaughter is wide. -/
namespace Talmud.ExaminingTheKnifeOnThreeSides
open Catalog

def paragraph11 : List String := ["רבינא", "ורב", "אחא", "בריה", "דרבא", "הוו", "יתבי", "קמיה", "דרב", "אשי", "אייתו", "סכין", "לקמיה", "דרב", "אשי", "לבדקה", "אמר", "ליה", "לרב", "אחא", "בריה", "דרבא", "בידקא", "בדקה", "אטופרא", "ואבישרא", "ואתלתא", "רוחתא", "אמר", "ליה", "יישר", "וכן", "אמר", "רב", "כהנא"]
def paragraph12 : List String := ["רב", "יימר", "אמר", "אטופרא", "ואבישרא", "צריכא", "אתלתא", "רוחתא", "לא", "צריכא", "מי", "לא", "א\"ר", "זירא", "אמר", "שמואל", "ליבן", "סכין", "ושחט", "בה", "שחיטתו", "כשרה", "שחידודה", "קודם", "לליבונה", "וקשיא", "לן", "האיכא", "צדדין", "ואמרינן", "בית", "השחיטה", "מרווח", "רווח", "הכא", "נמי", "בית", "השחיטה", "מרווח", "רווח"]

def words : List String := paragraph11 ++ paragraph12
abbrev checks (nail flesh sides : Bool) : Nat := (if nail then 1 else 0) + (if flesh then 1 else 0) + (if sides then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 0).take 3 = ["רבינא", "ורב", "אחא"]) else
  if p = «rav-aha-b-rava» then decide ((words.drop 1).take 5 = ["ורב", "אחא", "בריה", "דרבא", "הוו"]) else
  if p = «rav-ashi» then decide ((words.drop 13).take 3 = ["דרב", "אשי", "לבדקה"]) else
  if p = «rav-yeimar» then decide ((words.drop 35).take 3 = ["רב", "יימר", "אמר"]) else
  if p = «rav-zera» then decide ((words.drop 47).take 3 = ["א\"ר", "זירא", "אמר"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 48).take 3 = ["זירא", "אמר", "שמואל"]) else
  false

theorem textualCase  :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-aha-b-rava» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav-yeimar» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 24).take 4 = ["אטופרא", "ואבישרא", "ואתלתא", "רוחתא"]) ∧
    (checks true true true = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-aha-b-rava» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav-yeimar» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 38).take 7 = ["אטופרא", "ואבישרא", "צריכא", "אתלתא", "רוחתא", "לא", "צריכא"]) ∧
    (checks true true false = 2 ∧ checks true true true - checks true true false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ExaminingTheKnifeOnThreeSides
