import VerifiedTalmud.Catalog
/-! 25a:22. The flag records whether the deceased teacher accepted the practice. This follows the objection raised at his bier. The proposal was to place a Torah scroll on the bier. -/
namespace Talmud.TeacherDidNotHold
open Catalog

def words : List String := ["כי", "נח", "נפשיה", "דרב", "חסדא", "סבור", "לאותובי", "ספר", "תורה", "אפורייה", "אמר", "להו", "ר'", "יצחק", "מילתא", "דלרביה", "לא", "סבירא", "ליה", "אנן", "ניקום", "נעביד", "ליה"]

abbrev done (teacherAgreed : Bool) := teacherAgreed

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 4).take 1 = ["חסדא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 14).take 5 = ["מילתא", "דלרביה", "לא", "סבירא", "ליה"]) ∧
    (done false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 5).take 5 = ["סבור", "לאותובי", "ספר", "תורה", "אפורייה"]) ∧
    (done a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TeacherDidNotHold
