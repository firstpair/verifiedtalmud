import VerifiedTalmud.Catalog
/-! 32a:17–18. Take ten for each count as the first answer does. The Gemara goes on to ask which praises are meant. Each answer supplies a different set of ten. The counts coincide. -/
namespace Talmud.TenKingshipVerses
open Catalog

def paragraph17 : List String := ["גמ׳", "הני", "עשרה", "מלכיות", "כנגד", "מי", "אמר", "(רבי)", "כנגד", "עשרה", "הלולים", "שאמר", "דוד", "בספר", "תהלים", "הלולים", "טובא", "הוו", "הנך", "דכתיב", "בהו", "(תהלים", "קנ,", "ג)", "הללוהו", "בתקע", "שופר"]
def paragraph18 : List String := ["רב", "יוסף", "אמר", "כנגד", "עשרת", "הדברות", "שנאמרו", "לו", "למשה", "בסיני", "ר'", "יוחנן", "אמר", "כנגד", "עשרה", "מאמרות", "שבהן", "נברא", "העולם", "הי", "נינהו", "ויאמר"]

def words : List String := paragraph17 ++ paragraph18


def inPassage (p : Person) : Bool :=
  if p = «king-david» then decide ((words.drop 12).take 1 = ["דוד"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 28).take 1 = ["יוסף"]) else
  if p = «moses» then decide ((words.drop 35).take 1 = ["למשה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 38).take 1 = ["יוחנן"]) else
  false

theorem textualCase (k h : Nat) :
    (inPassage «king-david» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «moses» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 8).take 7 = ["כנגד", "עשרה", "הלולים", "שאמר", "דוד", "בספר", "תהלים"]) ∧
    (k = 10 → h = 10 → k = h) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (k d m : Nat) :
    (inPassage «king-david» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «moses» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 30).take 7 = ["כנגד", "עשרת", "הדברות", "שנאמרו", "לו", "למשה", "בסיני"] ∧
     (words.drop 40).take 6 = ["כנגד", "עשרה", "מאמרות", "שבהן", "נברא", "העולם"]) ∧
    (k = 10 → d = 10 → m = 10 → k = d ∧ d = m) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TenKingshipVerses
