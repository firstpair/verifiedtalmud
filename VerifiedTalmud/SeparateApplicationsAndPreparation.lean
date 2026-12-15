import VerifiedTalmud.Catalog
/-! 133a:19. The first coordinate records the missing grinding preparation and the second the missing mixture. They are independent conditions in the Mishnah. Separate application depends on the mixture clause alone. -/
namespace Talmud.SeparateApplicationsAndPreparation
open Catalog

def words : List String := ["אם", "לא", "שחק", "מע\"ש", "לועס", "בשיניו", "ונותן", "אם", "לא", "טרף", "יין", "ושמן", "מע\"ש", "ינתן", "זה", "בעצמו", "וזה", "בעצמו"]

abbrev omission65 (ground mixed : Bool) := (!ground, !mixed)

theorem textualCase (g m : Bool) :
    ((words.drop 0).take 7 = ["אם", "לא", "שחק", "מע\"ש", "לועס", "בשיניו", "ונותן"] ∧
     (words.drop 7).take 11 = ["אם", "לא", "טרף", "יין", "ושמן", "מע\"ש", "ינתן", "זה", "בעצמו", "וזה", "בעצמו"]) ∧
    (omission65 g m = (true,true) ↔ g = false ∧ m = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases m <;> decide

theorem consequence (m : Bool) :
    ((words.drop 7).take 11 = ["אם", "לא", "טרף", "יין", "ושמן", "מע\"ש", "ינתן", "זה", "בעצמו", "וזה", "בעצמו"]) ∧
    ((omission65 true m).2 = (omission65 false m).2 ∧ ((omission65 true m).2 = true ↔ m = false)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.SeparateApplicationsAndPreparation
