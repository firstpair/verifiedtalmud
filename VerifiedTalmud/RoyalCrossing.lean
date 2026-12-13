import VerifiedTalmud.Catalog

namespace Talmud.RoyalCrossing
open Catalog
set_option autoImplicit false

/- Smaller ranks have priority. At a fork a change of route does
   not by itself exhibit surrender of precedence. -/
def precedence (king : Person) (royal wedding funeral : Nat) :=
  king = «agrippa» ∧ royal < wedding ∧ wedding < funeral

def objection (p : Person) (waiverVisible : Prop) := p = «rav-ashi» ∧ waiverVisible

theorem all_three (r w f : Nat) (h : precedence «agrippa» r w f) :
    r+2 ≤ f ∧ ¬(w < r ∨ f < r) := by
  unfold precedence at h
  omega

theorem ordinary_reversal (r w f : Nat) (h : precedence «agrippa» r w f) :
    ¬precedence «agrippa» w r f := by
  unfold precedence at *
  omega

theorem route_ambiguity :
    ¬∃ response : Prop → Prop, ∀ changed fork,
      response changed ↔ objection «rav-ashi» (changed ∧ ¬fork) := by
  rintro ⟨g,h⟩
  have a := h True True
  have b := h True False
  simp [objection] at a b
  contradiction

end Talmud.RoyalCrossing
