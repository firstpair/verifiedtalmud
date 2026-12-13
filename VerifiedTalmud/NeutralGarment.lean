import VerifiedTalmud.Catalog

namespace Talmud.NeutralGarment
open Catalog

/- SOURCE: Jerusalem Talmud Kilayim 9:3:4.
MODELING: A three-color abstraction of Yoḥanan’s two concerns, modeling white and black as opposite mismatches. Other instructions in the paragraph are distinct preferences. -/

inductive Cloth where | white | black | neutral
def avoids (who : Person) (good : Bool) (c : Cloth) :=
  who = «rabbi-yochanan-b-napacha» ∧ c ≠ (if good then .black else .white)

theorem robust (c : Cloth) :
    (∀ b, avoids «rabbi-yochanan-b-napacha» b c) ↔ c = .neutral := by
  cases c <;> simp [Bool.forall_bool,avoids]

theorem singleState (b : Bool) :
    ∃ c, avoids «rabbi-yochanan-b-napacha» b c ∧
      ¬ avoids «rabbi-yochanan-b-napacha» (!b) c := by
  cases b
  · exact ⟨.black,by simp [avoids]⟩
  · exact ⟨.white,by simp [avoids]⟩

theorem whiteCase (b : Bool) :
    avoids «rabbi-yochanan-b-napacha» b .white ↔ b = true := by
  cases b <;> simp [avoids]

end Talmud.NeutralGarment
