import VerifiedTalmud.Catalog
/-! 10a:7. Holds naziriteship in all three cases. Holds no naziriteship in all three cases. -/
namespace Talmud.NaziriteDoorDispute
open Catalog

def words : List String := ["ואי", "איתמר", "הני", "תרתי", "הני", "הוא", "דקאמרי", "בית", "שמאי", "אבל", "דלת", "אימא", "מודו", "להו", "לבית", "הלל", "ואי", "תנא", "דלת", "בהא", "קאמרי", "בית", "הלל", "אבל", "בהך", "תרתי", "אימא", "מודו", "להו", "לבית", "שמאי", "קמשמע", "לן", "דלא"]

abbrev beitShammaiNazir4455 (figsOrMeat : Bool) : Bool := true
abbrev beitHillelNazir4455 (figsOrMeat : Bool) : Bool := false

theorem textualCase  :
    ((words.drop 7).take 9 = ["בית", "שמאי", "אבל", "דלת", "אימא", "מודו", "להו", "לבית", "הלל"]) ∧
    (∀ b, beitShammaiNazir4455 b = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 31).take 3 = ["קמשמע", "לן", "דלא"]) ∧
    (∀ b, beitHillelNazir4455 b = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NaziriteDoorDispute
