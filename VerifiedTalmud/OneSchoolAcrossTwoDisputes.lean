import VerifiedTalmud.Catalog
/-! 43b:15. In the objection Mar son of Ravina puts to Rava, consider two disputes in which opposite schools are lenient. A consistent choice of one school then takes exactly one of the two leniencies. For opposite leniencies, switching schools can select two leniencies or two stringencies. The accusation of taking both leniencies singles out only the first switch. -/
namespace Talmud.OneSchoolAcrossTwoDisputes
open Catalog

def words : List String := ["אמר", "מר", "בריה", "דרבינא", "מותבינא", "תיובתא", "כלפי", "סנאיה", "דרבא", "לעולם", "הלכתא", "כדברי", "ב\"ה", "והרוצה", "לעשות", "כדברי", "בית", "שמאי", "עושה", "כדברי", "בית", "הלל", "עושה", "מקולי", "בית", "שמאי", "ומקולי", "ב\"ה", "רשע"]

def choices (first second : Bool) := first == second

def inPassage (p : Person) : Bool :=
  if p = «mar-b-ravina» then decide ((words.drop 1).take 3 = ["מר", "בריה", "דרבינא"]) else
  if p = «rava» then decide ((words.drop 8).take 1 = ["דרבא"]) else
  false

theorem textualCase (x y : Bool) :
    (inPassage «mar-b-ravina» = true ∧
     inPassage «rava» = true ∧
     (words.drop 13).take 10 = ["והרוצה", "לעשות", "כדברי", "בית", "שמאי", "עושה", "כדברי", "בית", "הלל", "עושה"] ∧
     (words.drop 23).take 6 = ["מקולי", "בית", "שמאי", "ומקולי", "ב\"ה", "רשע"]) ∧
    (choices x y = true → (x && !y) = false ∧ (x || !y) = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> decide

theorem consequence (x y : Bool) :
    (inPassage «mar-b-ravina» = true ∧
     inPassage «rava» = true ∧
     (words.drop 23).take 6 = ["מקולי", "בית", "שמאי", "ומקולי", "ב\"ה", "רשע"]) ∧
    (choices x y = false ↔ (x = true ∧ y = false) ∨ (x = false ∧ y = true)) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> decide

end Talmud.OneSchoolAcrossTwoDisputes
