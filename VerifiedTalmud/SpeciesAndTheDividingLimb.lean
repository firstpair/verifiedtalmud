import VerifiedTalmud.Catalog
/-! 72b:1, 72b:5–7, 72b:8, 72b:14. The Rabbis extend removal of carcass impurity to the projecting fetal limb. Rabbi Meir questions extension beyond the animal’s own body. For the creature itself use the category that admits effective slaughter. Under the argument it includes a congenital tereifa but excludes the eight-month case. On Ulla’s analysis of the cloth comparison, contact during separation is exposed. Before separation it would need a different explanation. Treat an item destined for cutting as already cut for this purpose. That changes exposure even before physical separation. -/
namespace Talmud.SpeciesAndTheDividingLimb
open Catalog

def paragraph1 : List String := ["מה", "מצינו", "בטרפה", "ששחיטתה", "מטהרתה", "אף", "שחיטת", "בהמה", "תטהר", "את", "האבר"]
def paragraph5 : List String := ["טול", "לך", "מה", "שהבאת", "הרי", "שנולדה", "טרפה", "מן", "הבטן", "מנין"]
def paragraph6 : List String := ["לא", "אם", "אמרת", "בבהמה", "טמאה", "שכן", "אין", "במינה", "שחיטה", "תאמר", "בטרפה", "שיש", "במינה", "שחיטה"]
def paragraph7 : List String := ["בן", "שמנה", "חי", "אין", "שחיטתו", "מטהרתו", "לפי", "שאין", "במינו", "שחיטה:"]
def paragraph8 : List String := ["גמ׳", "אמאי", "טומאת", "בית", "הסתרים", "היא", "וטומאת", "בית", "הסתרים", "לא", "מטמיא", "לימא", "ר'", "מאיר", "לטעמיה"]
def paragraph14 : List String := ["רבינא", "אמר", "בגד", "לאו", "לחתיכה", "קאי", "עובר", "לחתיכה", "קאי", "וכל", "העומד", "לחתוך"]

def words : List String := paragraph1 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph14
def context72ap12 : List String := ["וחכמים", "אומרים", "מגע", "טרפה", "שחוטה"]
def context72bp2 : List String := ["אמר", "להם", "ר\"מ", "לא", "אם", "טיהרה", "שחיטת", "טרפה", "אותה", "דבר", "שגופה", "תטהר", "את", "האבר", "דבר", "שאינו", "גופה"]
def context72bp12 : List String := ["לאו", "איתמר", "עלה", "אמר", "עולא", "ל\"ש", "אלא", "שלשה", "על", "שלשה", "שנחלק"]
def context72bp14 : List String := ["רבינא", "אמר", "בגד", "לאו", "לחתיכה", "קאי", "עובר", "לחתיכה", "קאי", "וכל", "העומד", "לחתוך"]
def context73ap1 : List String := ["כחתוך", "דמי"]
def cleanses (kind body extendToLimb : Bool) := kind && (body || extendToLimb)
def exposed (severed destined : Bool) := severed || destined
def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((context72bp2.drop 0).take 3 = ["אמר", "להם", "ר\"מ"]) else
  if p = «ulla» then decide ((context72bp12.drop 3).take 2 = ["אמר", "עולא"]) else
  if p = «ravina-(i)» then decide ((context72bp14.drop 0).take 2 = ["רבינא", "אמר"]) else
  false

theorem limbAnalogy  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 5).take 6 = ["אף", "שחיטת", "בהמה", "תטהר", "את", "האבר"]) ∧
    (((context72ap12.drop 0).take 5 = ["וחכמים", "אומרים", "מגע", "טרפה", "שחוטה"]) ∧ (cleanses true false true ≠ cleanses true false false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem congenital (k : Bool) :
    ((words.drop 17).take 3 = ["טרפה", "מן", "הבטן"] ∧
     (words.drop 30).take 5 = ["תאמר", "בטרפה", "שיש", "במינה", "שחיטה"] ∧
     (words.drop 41).take 4 = ["לפי", "שאין", "במינו", "שחיטה:"]) ∧
    (cleanses k true false = k) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem hiddenContact  :
    (inPassage «rabbi-meir» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 51).take 5 = ["וטומאת", "בית", "הסתרים", "לא", "מטמיא"] ∧
     (words.drop 56).take 4 = ["לימא", "ר'", "מאיר", "לטעמיה"]) ∧
    (exposed false false ≠ exposed true false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem destined  :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 62).take 7 = ["בגד", "לאו", "לחתיכה", "קאי", "עובר", "לחתיכה", "קאי"]) ∧
    (((context73ap1.drop 0).take 2 = ["כחתוך", "דמי"]) ∧ (exposed false true = exposed true false ∧ exposed false false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SpeciesAndTheDividingLimb
