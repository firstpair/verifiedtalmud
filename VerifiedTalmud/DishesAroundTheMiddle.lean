import VerifiedTalmud.Catalog
/-! 57b:13. In Rabbi Bena’a’s answer to Rabbi Yoḥanan, suppose the scholar’s table divides into thirds of equal width. The uncovered strip for dishes is half as wide as the covered part. Retain the spatial features of the simile, food at the center and dishes around it. No dimensions for this table are inferred. -/
namespace Talmud.DishesAroundTheMiddle
open Catalog

def words : List String := ["ושל", "עם", "הארץ", "דומה"]
def context57bp9 : List String := ["בעא", "מיניה", "ר'", "יוחנן", "מרבי", "בנאה", "חלוק", "של", "ת\"ח", "כיצד", "כל", "שאין", "בשרו", "נראה", "מתחתיו", "טלית", "של", "ת\"ח", "כיצד", "כל", "שאין", "חלוקו", "נראה", "מתחתיו", "טפח", "שלחן", "של", "ת\"ח", "כיצד", "שני", "שלישי", "גדיל", "ושליש", "גלאי", "ועליו", "קערות", "וירק", "וטבעתו", "מבחוץ"]
def context58ap1 : List String := ["למדורה", "וקדרות", "מקיפות", "אותה"]


def third (length : Nat) := length / 3
def fireImage (centered encircled : Bool) := centered && encircled

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((context57bp9.drop 2).take 2 = ["ר'", "יוחנן"]) else
  if p = «rabbi-bannaah» then decide ((context57bp9.drop 4).take 2 = ["מרבי", "בנאה"]) else
  false

theorem firstTable (w : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-bannaah» = true ∧
     (context57bp9.drop 29).take 5 = ["שני", "שלישי", "גדיל", "ושליש", "גלאי"] ∧
     (words.drop 0).take 3 = ["ושל", "עם", "הארץ"]) ∧
    (third (3*w) = w ∧ 3*w - third (3*w) = 2 * third (3*w)) := by
  refine ⟨by decide, ?_⟩
  unfold third
  omega

theorem otherTable (middle ring : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-bannaah» = true ∧
     (context58ap1.drop 0).take 4 = ["למדורה", "וקדרות", "מקיפות", "אותה"] ∧
     (words.drop 0).take 4 = ["ושל", "עם", "הארץ", "דומה"]) ∧
    ((fireImage middle ring = true ↔ middle = true ∧ ring = true)) := by
  refine ⟨by decide, ?_⟩
  cases middle <;> cases ring <;> decide

end Talmud.DishesAroundTheMiddle
