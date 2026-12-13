import VerifiedTalmud.Catalog
/-! Nazir 4b:21–5a:14. SOURCE: Absalom and two proposed shorter
intervals. Compare the day-based accounts at a shared Friday anchor.
A twelve-month interval is not converted into a fixed number of days.
The chronology uses explicitly parameterized inclusive counting. -/
namespace Talmud.RoyalIntervals
open Catalog

def returns (person authority : Person) (days : Nat) :=
  person = «absalom» ∧
  ((authority = «rabbi-nehorai» ∧ days%30 = 0) ∨ (authority = «rabbi-yose-b-chalafta» ∧ days%7 = 0))

theorem coincidence (d : Nat) :
    returns «absalom» «rabbi-nehorai» d ∧ returns «absalom» «rabbi-yose-b-chalafta» d ↔ d%210 = 0 := by
  simp [returns,«rabbi-nehorai»,«rabbi-yose-b-chalafta»]; omega

theorem next (d : Nat) (h : 0 < d) (n : returns «absalom» «rabbi-nehorai» d) (y : returns «absalom» «rabbi-yose-b-chalafta» d) :
    210 ≤ d ∧ returns «absalom» «rabbi-nehorai» 210 ∧ returns «absalom» «rabbi-yose-b-chalafta» 210 := by
  rw [coincidence]
  have := (coincidence d).mp ⟨n,y⟩; omega

theorem seven_cycles (n : Nat) :
    returns «absalom» «rabbi-yose-b-chalafta» (30*n) ↔ n%7 = 0 := by
  simp [returns,«rabbi-nehorai»,«rabbi-yose-b-chalafta»]; omega

def permits (sage person : Person) (fri late feast : Prop) :=
  sage = «rabbi-yose-b-chalafta» ∧ (if person = «absalom» then fri ∧ late else fri ∨ feast)

theorem brothers (brother : Person) (ne : brother ≠ «absalom») (fri late feast : Prop) :
    (permits «rabbi-yose-b-chalafta» brother fri late feast ∧ ¬ permits «rabbi-yose-b-chalafta» «absalom» fri late feast) ↔
    (fri ∧ ¬ late) ∨ (¬ fri ∧ feast) := by
  simp [permits,ne]; grind

def months (speaker subject : Person) (n : Nat) :=
  speaker = «rabi» ∧ subject = «absalom» ∧ n = 12

theorem quarters (n q : Nat) (h : months «rabi» «absalom» n) :
    q+q+q+q = n ↔ q = 3 := by
  simp [months] at h; omega

theorem spacing (n : Nat) (h : months «rabi» «absalom» n) :
    3+3+3+3 = n ∧ 4+2+4+2 = n ∧
      (∀ a b : Nat, a+b+a+b = n ↔ a+b = 6) := by
  simp [months] at h; exact ⟨by omega,by omega,fun a b => by omega⟩

theorem irregular (a b c d n : Nat) (h : months «rabi» «absalom» n)
    (s : a+b+c+d = n) (u : ¬ (a=b ∧ b=c ∧ c=d)) :
    (a < 3 ∨ b < 3 ∨ c < 3 ∨ d < 3) ∧ (3 < a ∨ 3 < b ∨ 3 < c ∨ 3 < d) := by
  simp [months] at h; omega

def dating (reporter source leader : Person) (start request endYear : Nat) (inclusive : Bool) :=
  reporter = «rabbi-nehorai» ∧ source = «rabbi-yehoshua-b-hananyah» ∧ leader = «samuel-(prophet)» ∧ request = start + 9 ∧
    endYear + (if inclusive then 1 else 0) = request + 40

theorem endpoints (s r e : Nat) :
    (dating «rabbi-nehorai» «rabbi-yehoshua-b-hananyah» «samuel-(prophet)» s r e true ↔ r=s+9 ∧ e=s+48) ∧
    (dating «rabbi-nehorai» «rabbi-yehoshua-b-hananyah» «samuel-(prophet)» s r e false ↔ r=s+9 ∧ e=s+49) := by
  simp [dating]; omega

end Talmud.RoyalIntervals
