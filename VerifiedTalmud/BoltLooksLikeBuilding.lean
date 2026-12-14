import VerifiedTalmud.Catalog
/-! 102a:9. A true flag means the act has the appearance of building. The model uses only Abaye’s reason for the ruling Shmuel reports. -/
namespace Talmud.BoltLooksLikeBuilding
open Catalog

def words : List String := ["ואמר", "רב", "יהודה", "אמר", "שמואל", "הלכה", "כרבי", "יהודה", "בנקמז", "וטעמא", "מאי", "אמר", "אביי", "משום", "דמיחזי", "כבונה"]

abbrev permitted (looksLikeBuilding : Bool) := !looksLikeBuilding

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 0).take 3 = ["ואמר", "רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 4).take 1 = ["שמואל"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 6).take 2 = ["כרבי", "יהודה"]) else
  if p = «abaye» then decide ((words.drop 12).take 1 = ["אביי"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 13).take 3 = ["משום", "דמיחזי", "כבונה"]) ∧
    (permitted b = false ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 5).take 4 = ["הלכה", "כרבי", "יהודה", "בנקמז"]) ∧
    (permitted a = permitted b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.BoltLooksLikeBuilding
