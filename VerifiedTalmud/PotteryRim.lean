import VerifiedTalmud.Catalog

namespace Talmud.PotteryRim
open Catalog
set_option autoImplicit false

/- The two outcomes encode a preference in the reported comparison.
   The predicate B describes the scope of the cited baraita. -/
def huna (p : Person) (rule : Bool → Prop) :=
  p = «rav-huna» ∧ ¬rule false

def records (B rule : Bool → Prop) := ∀ rim, B rim → rule rim

theorem scope (B : Bool → Prop) :
    (∃ r, huna «rav-huna» r ∧ records B r) ↔ ¬B false := by
  constructor
  · rintro ⟨r,h,e⟩ hb
    exact h.2 (e false hb)
  · exact fun h => ⟨B,⟨rfl,h⟩,fun _ x => x⟩

def qualifiedReading (interpreter : Person) (r : Bool → Prop) :=
  interpreter = «rafram-(i)» ∧ records (fun rim => rim = true) r

theorem determines (r : Bool → Prop) (h : huna «rav-huna» r)
    (e : qualifiedReading «rafram-(i)» r) (b : Bool) :
    r b ↔ b = true := by
  cases b
  · simp [h.2]
  · simp [e.2 true rfl]

theorem still_distinct (r s : Bool → Prop) (h : huna «rav-huna» r)
    (opposed : s false) : ¬∀ b, r b ↔ s b :=
  fun eq => h.2 ((eq false).mpr opposed)

end Talmud.PotteryRim
