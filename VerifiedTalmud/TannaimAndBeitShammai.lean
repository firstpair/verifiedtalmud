import VerifiedTalmud.Catalog
/-! 94a:11. A true flag records that the two houses agree on this point, as the later teachers maintain according to Abaye. The difficulty assumes those teachers side with one house in a live dispute. It disappears once the houses agree. -/
namespace Talmud.TannaimAndBeitShammai
open Catalog

def words : List String := ["א\"ל", "רב", "פפא", "לאביי", "איכפל", "כל", "הני", "תנאי", "לאשמועינן", "כב\"ש", "א\"ל", "הכי", "קאמרי", "לא", "נחלקו", "בית", "שמאי", "וב\"ה", "בדבר", "זה"]

abbrev disputed (agreed : Bool) := !agreed
abbrev followsShammai (dispute : Bool) := dispute

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 2).take 1 = ["פפא"]) else
  if p = «abaye» then decide ((words.drop 3).take 1 = ["לאביי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 11).take 6 = ["הכי", "קאמרי", "לא", "נחלקו", "בית", "שמאי"]) ∧
    (disputed a = false ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 4).take 5 = ["איכפל", "כל", "הני", "תנאי", "לאשמועינן"]) ∧
    (followsShammai (disputed a) = true ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TannaimAndBeitShammai
