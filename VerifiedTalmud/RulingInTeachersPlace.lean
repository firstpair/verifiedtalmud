import VerifiedTalmud.Catalog
/-! 62b:12–13. A true flag places the ruling in the teacher’s own town during his lifetime. The report concerns even a simple question. The second report names Kafri. The model distinguishes the reports by place alone. -/
namespace Talmud.RulingInTeachersPlace
open Catalog

def paragraph12 : List String := ["א\"ל", "ר'", "יעקב", "בר", "אבא", "לאביי", "כגון", "מגלת", "תענית", "דכתיבא", "ומנחא", "מהו", "לאורויי", "באתרי", "דרביה", "א\"ל", "הכי", "א\"ר", "יוסף", "אפי'", "ביעתא", "בכותחא", "בעו", "מיניה", "מרב", "חסדא", "כל", "שני", "דרב", "הונא", "ולא", "אורי"]
def paragraph13 : List String := ["רב", "חסדא", "אורי", "בכפרי", "בשני", "דרב", "הונא"]

def words : List String := paragraph12 ++ paragraph13
abbrev ruled (inTeachersPlace : Bool) := !inTeachersPlace

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 5).take 1 = ["לאביי"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 18).take 1 = ["יוסף"]) else
  if p = «rav-chisda» then decide ((words.drop 25).take 1 = ["חסדא"]) else
  if p = «rav-huna» then decide ((words.drop 28).take 2 = ["דרב", "הונא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 22).take 10 = ["בעו", "מיניה", "מרב", "חסדא", "כל", "שני", "דרב", "הונא", "ולא", "אורי"]) ∧
    (ruled p = false ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (a b : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 32).take 7 = ["רב", "חסדא", "אורי", "בכפרי", "בשני", "דרב", "הונא"]) ∧
    (ruled a ≠ ruled b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.RulingInTeachersPlace
