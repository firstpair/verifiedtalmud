import VerifiedTalmud.Catalog
/-! Niddah 24a:1–3. Model the two opposed answers without
assuming the English assignment of each to a particular speaker.
The bare paired clause does not by itself decide the attribution.
No medical conclusion is modeled. -/
namespace Talmud.UnassignedPositions
open Catalog

def affirmative : List String := ["טרפה", "חיה"]
def negative : List String := ["טרפה", "אינה", "חיה"]

def opposed (a b : Person) (viewOf : Person → Bool) := viewOf a ≠ viewOf b
theorem negation : negative.eraseIdx 1 = affirmative ∧ negative.length = affirmative.length+1 := by decide
theorem reverse (v : Person → Bool) : opposed «rabbi-zakkai» «rabbi-yannai» v ↔ opposed «rabbi-yannai» «rabbi-zakkai» v := by
  unfold opposed
  exact ne_comm
theorem undetermined (b : Bool) :
    ∃ v, opposed «rabbi-zakkai» «rabbi-yannai» v ∧ v «rabbi-zakkai» = b := by
  refine ⟨fun p => if p = «rabbi-zakkai» then b else !b,?_⟩
  cases b <;> simp [opposed,show «rabbi-yannai» ≠ «rabbi-zakkai» by decide]
theorem determines (v w : Person → Bool) (a : opposed «rabbi-zakkai» «rabbi-yannai» v)
    (b : opposed «rabbi-zakkai» «rabbi-yannai» w) : v «rabbi-zakkai» = w «rabbi-zakkai» ↔ v «rabbi-yannai» = w «rabbi-yannai» := by
  unfold opposed at *
  cases e : v «rabbi-zakkai» <;> cases f : w «rabbi-zakkai» <;> cases g : v «rabbi-yannai» <;> cases i : w «rabbi-yannai» <;> simp_all

end Talmud.UnassignedPositions
