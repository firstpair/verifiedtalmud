import VerifiedTalmud.Catalog
import VerifiedTalmud.RoyalIntervals
/-! Temurah 14b:22–15a:1 and Nazir 5a:14. SOURCE: the request is in
Samuel's tenth year. MODEL: use completed year slots from the start
of the shared year as zero. The ten earlier slots are background.
Check the same interval with both year-label conventions in Nazir. -/
namespace Talmud.FortyYearBridge
open Catalog

def division : List String := ["שנה", "אחת", "שמלך", "שאול", "ושמואל", "ושתים", "שמלך", "שאול", "בעצמו", "ושלשים", "ושבע", "שמלך", "דוד"]

open RoyalIntervals

def reigns (judge king successor : Person) (joint alone later : Nat) :=
  judge = «samuel-(prophet)» ∧ king = «king-saul» ∧ successor = «king-david» ∧ joint=1 ∧ alone=2 ∧ later=37

theorem span (j s d : Nat) (h : reigns «samuel-(prophet)» «king-saul» «king-david» j s d) :
    j+s+d=40 ∧ 10+j+s+d=50 := by
  simp [reigns] at h
  omega

theorem infer (d : Nat) : reigns «samuel-(prophet)» «king-saul» «king-david» 1 2 d ↔ 1+2+d=40 := by
  simp [reigns]
  omega

theorem double (j s d : Nat) (h : reigns «samuel-(prophet)» «king-saul» «king-david» j s d) :
    j+(j+s)+d = 41 ∧ (j+s)+d-j = 39 := by
  simp [reigns] at h
  omega

theorem alignment (base r e j s d : Nat) (h : reigns «samuel-(prophet)» «king-saul» «king-david» j s d)
    (inclusive : Bool) (req : r=base+9) :
    dating «rabbi-nehorai» «rabbi-yehoshua-b-hananyah» «samuel-(prophet)» base r e inclusive ↔
      e + (if inclusive then 1 else 0) = r+j+s+d := by
  have := (span _ _ _ h).1
  simp [dating,req]
  omega

theorem lastLabel (base r e j s d : Nat) (h : reigns «samuel-(prophet)» «king-saul» «king-david» j s d)
    (hd : dating «rabbi-nehorai» «rabbi-yehoshua-b-hananyah» «samuel-(prophet)» base r e true) :
    dating «rabbi-nehorai» «rabbi-yehoshua-b-hananyah» «samuel-(prophet)» base r (e+1) false ∧ e+1 = r+j+s+d := by
  have := (span _ _ _ h).1
  simp [dating] at *
  omega

theorem restart (r j s d : Nat) (h : reigns «samuel-(prophet)» «king-saul» «king-david» j s d) :
    (r+j+s)+40 = (r+j+s+d)+3 := by
  simp [reigns] at h
  omega

end Talmud.FortyYearBridge
