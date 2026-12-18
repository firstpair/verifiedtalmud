import VerifiedTalmud.Catalog
/-! 78b:12. To keep her property from her husband; the flag says whether she wrote it to her daughter. She wrote it to her daughter, married and was divorced. -/
namespace Talmud.PropertyWrittenToHerDaughter
open Catalog

def words : List String := ["ההיא", "איתתא", "דבעיא", "דתברחינהו", "לנכסה", "מגברה", "כתבתינהו", "לברתה", "אינסיבה", "ואיגרשה"]

abbrev hidden2754 (toDaughter : Bool) : Bool := toDaughter

theorem textualCase  :
    ((words.drop 0).take 6 = ["ההיא", "איתתא", "דבעיא", "דתברחינהו", "לנכסה", "מגברה"]) ∧
    (hidden2754 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 4 = ["כתבתינהו", "לברתה", "אינסיבה", "ואיגרשה"]) ∧
    (hidden2754 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PropertyWrittenToHerDaughter
