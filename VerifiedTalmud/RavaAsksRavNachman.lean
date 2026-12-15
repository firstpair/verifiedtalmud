import VerifiedTalmud.Catalog
/-! 44a:17. Rava raises a dilemma before Rav Naḥman; the question continues on the next page. The first flag is that the student asks; the second that the teacher has already answered. Rava asks; Rav Naḥman is asked. If the teacher has already answered, it is no longer an open dilemma. -/
namespace Talmud.RavaAsksRavNachman
open Catalog

def words : List String := ["בעא", "מיניה", "רבא", "מרב", "נחמן"]

abbrev dilemmaRaised (studentAsks teacherAnswers : Bool) : Bool := studentAsks && !teacherAnswers

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["רבא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 3).take 2 = ["מרב", "נחמן"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 0).take 2 = ["בעא", "מיניה"]) ∧
    (dilemmaRaised true false = true ∧ dilemmaRaised false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (s : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 2).take 3 = ["רבא", "מרב", "נחמן"]) ∧
    (dilemmaRaised s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.RavaAsksRavNachman
