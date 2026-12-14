import VerifiedTalmud.Catalog
/-! 76b:16. The paragraph itself identifies Arioch as Shmuel. Shmuel is said to have retracted in favour of Rav. -/
namespace Talmud.AriochIsShmuel
open Catalog

def words : List String := ["כי", "סליק", "ר'", "זירא", "אשכחיה", "לרב", "ירמיה", "דיתיב", "וקאמר", "לה", "להא", "שמעתא", "א\"ל", "יישר", "וכן", "תרגמה", "אריוך", "בבבל", "אריוך", "מנו", "שמואל", "והא", "מיפלג", "פליג", "הדר", "ביה", "שמואל", "לגביה", "דרב"]

abbrev arioch : Person := «shmuel-(amora)»
abbrev retractedToward (p : Person) : Option Person := if p = «shmuel-(amora)» then some «rav» else none

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 3).take 1 = ["זירא"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 5).take 2 = ["לרב", "ירמיה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 20).take 1 = ["שמואל"]) else
  if p = «rav» then decide ((words.drop 28).take 1 = ["דרב"]) else
  false

theorem textualCase  :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     (words.drop 14).take 7 = ["וכן", "תרגמה", "אריוך", "בבבל", "אריוך", "מנו", "שמואל"]) ∧
    (arioch = «shmuel-(amora)») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     (words.drop 24).take 5 = ["הדר", "ביה", "שמואל", "לגביה", "דרב"]) ∧
    (retractedToward «shmuel-(amora)» = some «rav») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AriochIsShmuel
