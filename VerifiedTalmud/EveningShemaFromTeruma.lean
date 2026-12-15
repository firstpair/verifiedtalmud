import VerifiedTalmud.Catalog
/-! 2b:5. The numbers are a start time, an end time and the time one recites, in minutes. The mishna starts the time when the priests enter to eat their teruma; reciting inside the window means reciting no earlier than its start. The baraita runs the time until the poor man rises from his meal. Reciting inside the window means reciting before its end, and so the window must have a positive length. -/
namespace Talmud.EveningShemaFromTeruma
open Catalog

def words : List String := ["אמר", "מר", "משעה", "שהכהנים", "נכנסין", "לאכול", "בתרומתן", "ורמינהו", "מאימתי", "קורין", "את", "שמע", "בערבין", "משהעני", "נכנס", "לאכול", "פיתו", "במלח", "עד", "שעה", "שעומד", "ליפטר", "מתוך", "סעודתו."]

abbrev inWindow (s f t : Nat) : Prop := s ≤ t ∧ t < f

theorem textualCase (s f t : Nat) :
    ((words.drop 2).take 5 = ["משעה", "שהכהנים", "נכנסין", "לאכול", "בתרומתן"]) ∧
    (inWindow s f t → s ≤ t) := by
  refine ⟨by decide, ?_⟩
  unfold inWindow
  intro h
  omega

theorem consequence (s f t : Nat) :
    ((words.drop 18).take 5 = ["עד", "שעה", "שעומד", "ליפטר", "מתוך"]) ∧
    (inWindow s f t → t < f ∧ s < f) := by
  refine ⟨by decide, ?_⟩
  unfold inWindow
  intro h
  omega

end Talmud.EveningShemaFromTeruma
