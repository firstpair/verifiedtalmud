import VerifiedTalmud.Catalog

namespace Talmud.HezekiahConsult
open Catalog
set_option autoImplicit false

def fits (speaker king : Person) (required courtesy asked : Bool) :=
  speaker = «rav-ashi» ∧ king = «hezekiah» ∧ asked = (!required || courtesy)

theorem no_diagnosis (r : Bool) :
    ∃ c, fits «rav-ashi» «hezekiah» r c true := by
  exact ⟨true,by simp [fits]⟩

theorem conditional (c : Bool) :
    (∀ r, fits «rav-ashi» «hezekiah» r c true → r = false) ↔ c = false := by
  cases c <;> simp [fits,Bool.forall_bool]

end Talmud.HezekiahConsult
