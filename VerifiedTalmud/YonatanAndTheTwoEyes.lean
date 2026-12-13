import VerifiedTalmud.Catalog
/-! 88b:2. A search for the two-word expression “with one of your eyes” finds it in the quoted verse and the first stage of Rabbi Yonatan’s interpretation. The second stage uses a distinct two-word expression. Model the two stages as initial commitment and performance. Among ordered pairs of stages the numerical image increases only for movement from the first stage to performance. -/
namespace Talmud.YonatanAndTheTwoEyes
open Catalog

def words : List String := ["א\"ר", "שמואל", "בר", "נחמני", "א\"ר", "יונתן", "מאי", "דכתיב", "(שיר", "השירים", "ד,", "ט)", "לבבתני", "אחותי", "כלה", "לבבתני", "באחת", "מעיניך", "בתחילה", "באחת", "מעיניך", "לכשתעשי", "בשתי", "עיניך", "אמר", "עולא", "עלובה", "כלה", "מזנה", "בתוך", "חופתה", "אמר", "רב", "מרי", "ברה", "דבת", "שמואל", "מאי", "קרא", "(שיר", "השירים", "א,", "יב)", "עד", "שהמלך", "במסיבו", "נרדי", "וגו'", "אמר", "רב", "ועדיין", "חביבותא", "היא", "גבן", "דכתי'", "נתן", "ולא", "כתב", "הסריח", "ת\"ר", "עלובין", "ואינן", "עולבין", "שומעין", "חרפתן", "ואינן", "משיבין", "עושין", "מאהבה", "ושמחין", "ביסורין", "עליהן", "הכתוב", "אומר", "(שופטים", "ה,", "לא)", "ואוהביו", "כצאת", "השמש", "בגבורתו"]

def imageCount (acted : Bool) := if acted then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 1).take 3 = ["שמואל", "בר", "נחמני"]) else
  if p = «rabbi-yonatan» then decide ((words.drop 5).take 1 = ["יונתן"]) else
  if p = «ulla» then decide ((words.drop 25).take 1 = ["עולא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 15).take 3 = ["לבבתני", "באחת", "מעיניך"] ∧
     (words.drop 18).take 3 = ["בתחילה", "באחת", "מעיניך"] ∧
     (words.drop 21).take 3 = ["לכשתעשי", "בשתי", "עיניך"]) ∧
    (((List.range words.length).filter fun i => (words.drop i).take 2 == (words.drop 16).take 2).length = 2 ∧ (words.drop 16).take 2 ≠ (words.drop 22).take 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (x y : Bool) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 18).take 6 = ["בתחילה", "באחת", "מעיניך", "לכשתעשי", "בשתי", "עיניך"]) ∧
    (imageCount x < imageCount y ↔ x = false ∧ y = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> decide

end Talmud.YonatanAndTheTwoEyes
