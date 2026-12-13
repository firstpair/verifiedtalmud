import VerifiedTalmud.Catalog
/-! 20a:9-16. Two reports of study with Akiva and Yishmael. The proposed chronology is distinguished from the unresolved attribution of the prohibition. -/
namespace Talmud.MeirTeacherOrder
open Catalog

def lessons (student : Person) :=
  if student = «rabbi-meir» then [«rabbi-akiva», «rabbi-yishmael-b-elisha», «rabbi-akiva»] else []
def soleBan (teacher : Person) (first second : Person) :=
  teacher = first ∧ teacher = second


theorem both  :
    (lessons «rabbi-meir»).take 2 = [«rabbi-akiva», «rabbi-yishmael-b-elisha»] ∧ (lessons «rabbi-meir»).drop 1 = [«rabbi-yishmael-b-elisha», «rabbi-akiva»] := by decide

theorem attribution (teacher : Person) :
    ¬soleBan teacher «rabbi-akiva» «rabbi-yishmael-b-elisha» := by intro h; have bad : «rabbi-akiva» = «rabbi-yishmael-b-elisha» := h.1.symm.trans h.2; revert bad; decide

end Talmud.MeirTeacherOrder
