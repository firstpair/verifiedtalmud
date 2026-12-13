import VerifiedTalmud.Catalog

namespace Talmud.PerpetuityTest
open Catalog
set_option autoImplicit false

/- The locative and temporal expressions are distinct flags.
   "Permanent" represents the proposed strong reading only. -/
def test (p : Person) (there temporalMarker permanent : Prop) :=
  p = «ulla» ∧ (there ∧ temporalMarker → permanent)

theorem weakening (s u p : Prop) (allUses : u → p) : test «ulla» s u p :=
  ⟨rfl,fun h => allUses h.2⟩

theorem first_objection (s : Prop) :
    test «ulla» s True False ↔ ¬s := by simp [test]

theorem final_objection (s u p : Prop) (h : test «ulla» s u p)
    (locative : s) (temporal : u) (dispersed : ¬p) : False :=
  dispersed (h.2 ⟨locative,temporal⟩)

end Talmud.PerpetuityTest
