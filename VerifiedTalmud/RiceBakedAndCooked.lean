import VerifiedTalmud.Catalog
/-! 37a:6–9. The flags mark rice and that it was baked or cooked. On the Tosefta one blesses “Who creates kinds of nourishment” even if the pieces are intact, which refutes Rav and Shmuel. The flags mark Rabbi Yoḥanan ben Nuri’s view, rice, and intact pieces. He counts rice as a grain, so intact rice bread takes “Who brings forth bread”; on the Rabbis’ view it does not. -/
namespace Talmud.RiceBakedAndCooked
open Catalog

def paragraph6 : List String := ["ורבנן", "לא", "והתניא", "הכוסס", "את", "החטה", "מברך", "עליה", "בורא", "פרי", "האדמה", "טחנה", "אפאה", "ובשלה", "בזמן", "שהפרוסות", "קיימות", "בתחלה", "מברך", "עליה", "המוציא", "לחם", "מן", "הארץ", "ולבסוף", "מברך", "עליה", "ג'", "ברכות", "אם", "אין", "הפרוסות", "קיימות", "בתחלה", "מברך", "עליה", "בורא", "מיני", "מזונות", "ולבסוף", "מברך", "עליה", "ברכה", "אחת", "מעין", "ג'"]
def paragraph7 : List String := ["הכוסס", "את", "האורז", "מברך", "עליו", "ב\"פ", "האדמה", "טחנו", "אפאו", "ובשלו", "אף", "על", "פי", "שהפרוסות", "קיימות", "בתחלה", "מברך", "עליו", "בורא", "מיני", "מזונות", "ולבסוף", "מברך", "עליו", "ברכה", "אחת", "מעין", "שלש"]
def paragraph8 : List String := ["מני", "אילימא", "ר'", "יוחנן", "בן", "נורי", "היא", "דאמר", "אורז", "מין", "דגן", "הוא", "המוציא", "לחם", "מן", "הארץ", "ושלש", "ברכות", "בעי", "ברוכי"]
def paragraph9 : List String := ["אלא", "לאו", "רבנן", "היא", "ותיובתא", "דרב", "ושמואל"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
abbrev mezonot (rice cookedOrBaked : Bool) : Bool := rice && cookedOrBaked
abbrev hamotzi (nuriView rice piecesIntact : Bool) : Bool := piecesIntact && (!rice || nuriView)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yohanan-b-nuri» then decide ((words.drop 76).take 5 = ["ר'", "יוחנן", "בן", "נורי", "היא"]) else
  if p = «rav» then decide ((words.drop 98).take 2 = ["ותיובתא", "דרב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 99).take 2 = ["דרב", "ושמואל"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yohanan-b-nuri» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 56).take 11 = ["אף", "על", "פי", "שהפרוסות", "קיימות", "בתחלה", "מברך", "עליו", "בורא", "מיני", "מזונות"]) ∧
    (mezonot true true = true ∧ mezonot r false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (n p : Bool) :
    (inPassage «rabbi-yohanan-b-nuri» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 81).take 5 = ["דאמר", "אורז", "מין", "דגן", "הוא"]) ∧
    (hamotzi true true true = true ∧ hamotzi false true p = false ∧ hamotzi n false true = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases p <;> decide

end Talmud.RiceBakedAndCooked
