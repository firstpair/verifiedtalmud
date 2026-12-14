import VerifiedTalmud.Catalog
/-! 89b:5–7. The first flag marks the large roof and the second records residents on both roofs. This is the qualification Abaye reminds Rav Yosef he had taught in the name of Rav Yehuda and Shmuel. -/
namespace Talmud.AdjacentRoofsResidents
open Catalog

def paragraph5 : List String := ["אמר", "רב", "יוסף", "לא", "שמיע", "לי", "הא", "שמעתא", "א\"ל", "אביי", "את", "אמרת", "ניהלן", "ואהא", "אמרת", "ניהלן", "גג", "גדול", "הסמוך", "לקטן", "הגדול", "מותר", "והקטן", "אסור"]
def paragraph6 : List String := ["ואמרת", "לן", "עלה", "אמר", "רב", "יהודה", "אמר", "שמואל", "לא", "שנו", "אלא", "שיש", "דיורין", "על", "זה", "ודיורין", "על", "זה", "דהויא", "לה", "הא", "דקטן", "מחיצה", "נדרסת"]
def paragraph7 : List String := ["אבל", "אין", "דיורין", "על", "זה", "ועל", "זה", "שניהן", "מותרין"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev permitted (large residents : Bool) := large || !residents

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 2).take 1 = ["יוסף"]) else
  if p = «abaye» then decide ((words.drop 9).take 1 = ["אביי"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 29).take 1 = ["יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 31).take 1 = ["שמואל"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 20).take 4 = ["הגדול", "מותר", "והקטן", "אסור"]) ∧
    (permitted l true = true ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (l : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 32).take 10 = ["לא", "שנו", "אלא", "שיש", "דיורין", "על", "זה", "ודיורין", "על", "זה"] ∧
     (words.drop 48).take 9 = ["אבל", "אין", "דיורין", "על", "זה", "ועל", "זה", "שניהן", "מותרין"]) ∧
    (permitted l false = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.AdjacentRoofsResidents
