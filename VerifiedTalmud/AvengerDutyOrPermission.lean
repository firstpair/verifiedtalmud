import VerifiedTalmud.Catalog
/-! 12a:8. A true flag marks the blood avenger. For him it is a duty and for others a permission. Both count as allowed here. Rabbi Akiva permits only the avenger and holds everyone else liable. -/
namespace Talmud.AvengerDutyOrPermission
open Catalog

def words : List String := ["רוצח", "שיצא", "חוץ", "לתחום", "וכו':", "ת\"ר", "(במדבר", "לה,", "כז)", "ורצח", "גואל", "הדם", "את", "הרוצח", "מצוה", "ביד", "גואל", "הדם", "אין", "גואל", "הדם", "רשות", "ביד", "כל", "אדם", "דברי", "רבי", "יוסי", "הגלילי", "ר'", "עקיבא", "אומר", "רשות", "ביד", "גואל", "הדם", "וכל", "אדם", "חייבין", "עליו"]

abbrev galileanAllows (_avenger : Bool) := true
abbrev akivaAllows (avenger : Bool) := avenger

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 27).take 2 = ["יוסי", "הגלילי"]) else
  if p = «rabbi-akiva» then decide ((words.drop 30).take 1 = ["עקיבא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 14).take 11 = ["מצוה", "ביד", "גואל", "הדם", "אין", "גואל", "הדם", "רשות", "ביד", "כל", "אדם"]) ∧
    (galileanAllows a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 32).take 8 = ["רשות", "ביד", "גואל", "הדם", "וכל", "אדם", "חייבין", "עליו"]) ∧
    (galileanAllows a ≠ akivaAllows a ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.AvengerDutyOrPermission
