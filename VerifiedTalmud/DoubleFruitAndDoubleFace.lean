import VerifiedTalmud.Catalog
/-! 18a:14–15. The Greek prefix is read as two. Count the crops of one year. Count one face in front and one behind, as the verse he cites says. -/
namespace Talmud.DoubleFruitAndDoubleFace
open Catalog

def paragraph14 : List String := ["תנן", "התם", "ר'", "יהודה", "אומר", "כל", "השיתין", "פטורין", "חוץ", "מן", "הדיופרא", "מאי", "דיופרא", "אמר", "עולא", "אילן", "העושה", "דיו", "פירות", "בשנה"]
def paragraph15 : List String := ["א\"ר", "ירמיה", "בן", "אלעזר", "דיו", "פרצוף", "פנים", "היה", "לו", "לאדם", "הראשון", "שנאמר", "(תהלים", "קלט,", "ה)", "אחור", "וקדם", "צרתני", "כתיב", "(בראשית", "ב,", "כב)", "ויבן", "ה'", "אלהים", "את", "הצלע", "וגו'", "רב", "ושמואל", "חד", "אמר", "פרצוף", "וחד", "אמר", "זנב"]

def words : List String := paragraph14 ++ paragraph15


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 3).take 4 = ["יהודה", "אומר", "כל", "השיתין"]) else
  if p = «ulla» then decide ((words.drop 14).take 1 = ["עולא"]) else
  if p = «rebbi-jeremiah-b-eleazar» then decide ((words.drop 21).take 3 = ["ירמיה", "בן", "אלעזר"]) else
  if p = «adam» then decide ((words.drop 29).take 2 = ["לאדם", "הראשון"]) else
  false

theorem textualCase (crops : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «ulla» = true ∧
     inPassage «rebbi-jeremiah-b-eleazar» = true ∧
     inPassage «adam» = true ∧
     (words.drop 15).take 5 = ["אילן", "העושה", "דיו", "פירות", "בשנה"]) ∧
    (crops = 2 → crops > 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (front back : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «ulla» = true ∧
     inPassage «rebbi-jeremiah-b-eleazar» = true ∧
     inPassage «adam» = true ∧
     (words.drop 24).take 7 = ["דיו", "פרצוף", "פנים", "היה", "לו", "לאדם", "הראשון"]) ∧
    (front = 1 → back = 1 → front + back = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.DoubleFruitAndDoubleFace
