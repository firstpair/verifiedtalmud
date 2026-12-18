import VerifiedTalmud.Catalog
/-! 26a:12. At 26a:10–11 the first tanna holds that Jerusalem was not apportioned to the tribes, and Rabbi Yehuda holds that it was. Treat exemption as common ownership or a sacred site. The tanna’im who disagree appear at 26a:13. Combine the two positions at 26a:11. Only a sacred site is exempt under each. -/
namespace Talmud.JerusalemAndTheTribalPortions
open Catalog

def words : List String := ["ובפלוגתא", "דהני", "תנאי"]

def context26ap11 : List String := ["במאי", "קמיפלגי", "ת\"ק", "סבר", "לא", "נתחלקה", "ירושלים", "לשבטים", "ורבי", "יהודה", "סבר", "נתחלקה", "ירושלים", "לשבטים"]
abbrev exempt2149 (apportioned sacred : Bool) := !apportioned || sacred
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((context26ap11.drop 8).take 2 = ["ורבי", "יהודה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 3 = ["ובפלוגתא", "דהני", "תנאי"]) ∧
    (exempt2149 false s ≠ exempt2149 true s ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 3 = ["ובפלוגתא", "דהני", "תנאי"]) ∧
    ((exempt2149 false s && exempt2149 true s) = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.JerusalemAndTheTribalPortions
