import VerifiedTalmud.Catalog
/-! 53b:9–11. The flags mark an intentional act and the one who cooked. Only others, and only after an unwitting act, may eat. He fines for rabbinic law; for Torah law only in the case of libation, because of the severity of idolatry. -/
namespace Talmud.FinesForRabbinicAndTorahLaw
open Catalog

def paragraph9 : List String := ["ר'", "יוחנן", "הסנדלר", "אומר", "בשוגג", "יאכל", "למוצאי", "שבת", "לאחרים", "ולא", "לו", "במזיד", "לא", "יאכל", "עולמית", "לא", "לו", "ולא", "לאחרים", "קשיא", "דרבי", "מאיר", "אדרבי", "מאיר", "קשיא", "דרבי", "יהודה", "אדרבי", "יהודה"]
def paragraph10 : List String := ["דר\"מ", "אדרבי", "מאיר", "לא", "קשיא", "כי", "קניס", "בדרבנן", "בדאורייתא", "לא", "קניס"]
def paragraph11 : List String := ["והא", "מנסך", "דאורייתא", "הוא", "וקא", "קניס", "משום", "חומרא", "דעבודת", "כוכבים", "קנס", "ליה"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev mayEatAfter (intentional forSelf : Bool) := !intentional && !forSelf
abbrev meirFines (rabbinic idolatry : Bool) := rabbinic || idolatry

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yohanan-hasandlar» then decide ((words.drop 0).take 4 = ["ר'", "יוחנן", "הסנדלר", "אומר"]) else
  if p = «rabbi-meir» then decide ((words.drop 19).take 5 = ["קשיא", "דרבי", "מאיר", "אדרבי", "מאיר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 24).take 5 = ["קשיא", "דרבי", "יהודה", "אדרבי", "יהודה"]) else
  false

theorem textualCase (i s : Bool) :
    (inPassage «rabbi-yohanan-hasandlar» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 11).take 4 = ["במזיד", "לא", "יאכל", "עולמית"]) ∧
    (mayEatAfter i s = true ↔ i = false ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases s <;> decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-yohanan-hasandlar» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 34).take 6 = ["כי", "קניס", "בדרבנן", "בדאורייתא", "לא", "קניס"]) ∧
    (meirFines false i = true ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.FinesForRabbinicAndTorahLaw
