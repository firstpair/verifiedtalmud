import VerifiedTalmud.Catalog
/-! 23b:13–16. The flags mark that the handful was taken from the offering and that the mixture was burned. Only the meal offering whose handful was taken counts for its owner. The flags mark a mixture of the same kind and that both components ascend to the altar. On the Rabbis’ view only items that ascend do not nullify each other; same with same is otherwise nullified. Rabbi Yehuda is the Tanna; Rabbi Hiyya and Rabbi Zeira are cited for their readings of him. -/
namespace Talmud.HandfulAmongUnseparatedMealOffering
open Catalog

def paragraph13 : List String := ["ת\"ש", "הקומץ", "שנתערב", "במנחה", "שלא", "נקמצה", "לא", "יקטיר", "ואם", "הקטיר", "זו", "שנקמצה", "עלתה", "לבעלים", "וזו", "שלא", "נקמצה", "לא", "עלתה", "לבעלים", "ולא", "קא", "מבטיל", "ליה", "טיבלא", "לקומץ"]
def paragraph14 : List String := ["מני", "אי", "רבנן", "הא", "אמרי", "עולין", "הוא", "דלא", "מבטלי", "הדדי", "הא", "מין", "במינו", "בטיל", "אלא", "פשיטא", "ר'", "יהודה"]
def paragraph15 : List String := ["בשלמא", "למ\"ד", "בתר", "מבטל", "אזלינן", "מבטל", "הוי", "כבטל", "דכל", "פורתא", "חזי", "למקמץ", "מיניה", "והוי", "ליה", "מין", "ומינו", "ומין", "במינו", "לא", "בטל"]
def paragraph16 : List String := ["אלא", "למ\"ד", "בתר", "בטל", "אזלינן", "קומץ", "מי", "קא", "הוי", "טיבלא", "לימא", "דלא", "כרבי", "חייא", "הא", "נמי", "כדרבי", "זירא"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16
abbrev fulfilled (handfulTaken burned : Bool) : Bool := handfulTaken && burned
abbrev nullified (sameKind bothAscend : Bool) : Bool := sameKind && !bothAscend

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 40).take 4 = ["אלא", "פשיטא", "ר'", "יהודה"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 76).take 3 = ["דלא", "כרבי", "חייא"]) else
  if p = «rav-zera» then decide ((words.drop 81).take 2 = ["כדרבי", "זירא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 10).take 10 = ["זו", "שנקמצה", "עלתה", "לבעלים", "וזו", "שלא", "נקמצה", "לא", "עלתה", "לבעלים"]) ∧
    (fulfilled true true = true ∧ fulfilled false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 31).take 9 = ["עולין", "הוא", "דלא", "מבטלי", "הדדי", "הא", "מין", "במינו", "בטיל"]) ∧
    (nullified true true = false ∧ nullified true false = true ∧ nullified false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.HandfulAmongUnseparatedMealOffering
