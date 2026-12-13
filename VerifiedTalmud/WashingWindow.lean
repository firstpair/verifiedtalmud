import VerifiedTalmud.Catalog

namespace Talmud.WashingWindow
open Catalog

/- SOURCE: Niddah 66b:6–8.
MODELING: Compare only the two reports of Rava on the subsequently found obstruction. Use a fixed positive day length and a variable proximity bound in arbitrary ticks. The text supplies no numerical cutoff. -/

def excuses (p : Person) (clock : Bool) (day bound start finish : Nat) :=
  p = rava ∧ (if clock then finish ≤ start + bound else start / day = finish / day)

theorem crosses (d b : Nat) (hd : 0 < d) (hb : 0 < b) :
    excuses rava true d b (d-1) d ∧ ¬ excuses rava false d b (d-1) d := by
  simp [excuses,Nat.div_eq_of_lt (show d-1 < d by omega),Nat.div_self hd]
  <;> omega

theorem delayed (d b : Nat) (h : b+1 < d) :
    excuses rava false d b 0 (b+1) ∧ ¬excuses rava true d b 0 (b+1) := by
  simp [excuses,Nat.div_eq_of_lt h]

theorem earliest (d b : Nat) :
    (∃ t, t < d ∧ ¬ excuses rava true d b 0 t) ↔ b+1 < d := by
  simp only [excuses,eq_self,true_and,ite_true,Nat.zero_add]
  constructor
  · rintro ⟨_,_,_⟩
    omega
  · exact fun h => ⟨_,h,by omega⟩

end Talmud.WashingWindow
