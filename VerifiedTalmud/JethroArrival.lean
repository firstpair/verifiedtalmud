import VerifiedTalmud.Catalog

namespace Talmud.JethroArrival
open Catalog

/- SOURCE: Jerusalem Talmud Megillah 1:11:5.
MODELING: Treat hearing the giving of the Torah as subsequent to or simultaneous with it, and travel as strictly later than hearing. The alternatives for Judah and Yannai are exclusive. No specific historical chronology assigned. -/

def hears (subject : Person) (event news arrival : Nat) :=
  subject = «yitro» ∧ event ≤ news ∧ news < arrival
def alternatives (other : Person) (judahAfter otherAfter : Prop) :=
  other = «rabbi-yannai» ∧ ((judahAfter ∧ ¬ otherAfter) ∨ (¬ judahAfter ∧ otherAfter))

theorem assignReading {e h a} {y : Prop} (heard : hears «yitro» e h a)
    (split : alternatives «rabbi-yannai» (e < a) y) : e < a ∧ ¬ y := by
  have t := Nat.lt_of_le_of_lt heard.2.1 heard.2.2
  exact ⟨t,(split.2.resolve_right (fun z => z.1 t)).2⟩

theorem possibleNews (e a : Nat) : (∃ h, hears «yitro» e h a) ↔ e < a := by
  constructor
  · rintro ⟨h,_,le,lt⟩
    omega
  · exact fun h => ⟨e,rfl,Nat.le_refl _,h⟩

theorem earlierNotice (sea torah : Nat) (sep : sea+1 < torah) :
    ∃ a b, hears «yitro» sea sea a ∧ hears «yitro» sea sea b ∧
      a < torah ∧ torah < b := by
  exact ⟨sea+1,torah+1,⟨rfl,by omega⟩,⟨rfl,by omega⟩,sep,by omega⟩

end Talmud.JethroArrival
