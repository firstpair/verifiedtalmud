import VerifiedTalmud.Catalog
/-! 38a:1. A true flag classifies the dish as bread. Rav Yosef denies that classification. Only the choice between bread and mere dough is modeled. -/
namespace Talmud.DoughOfTheGround
open Catalog

def words : List String := ["כעבין", "חייבין", "כלמודין", "פטורים", "א\"ל", "אביי", "לרב", "יוסף", "האי", "כובא", "דארעא", "מאי", "מברכין", "עלויה", "א\"ל", "מי", "סברת", "נהמא", "הוא", "גובלא", "בעלמא", "הוא", "ומברכין", "עלויה", "בורא", "מיני", "מזונות"]

abbrev mezonot (bread : Bool) := !bread

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 5).take 1 = ["אביי"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 7).take 1 = ["יוסף"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 15).take 7 = ["מי", "סברת", "נהמא", "הוא", "גובלא", "בעלמא", "הוא"]) ∧
    (mezonot b = true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 22).take 5 = ["ומברכין", "עלויה", "בורא", "מיני", "מזונות"]) ∧
    (mezonot a ≠ mezonot b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.DoughOfTheGround
