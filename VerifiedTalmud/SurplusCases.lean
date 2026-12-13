import VerifiedTalmud.Catalog

namespace Talmud.SurplusCases
open Catalog
set_option autoImplicit false

/- True means grazing. The two switches represent the two possible concessions. -/
def account (p : Person) (cessionE cessionS substitute : Bool) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then cessionE && substitute
  else substitute || !cessionS

abbrev dispute (p : Person) (a b s : Bool) :=
  account p a b s ≠ (s || !b)

theorem necessary (a b : Bool) :
    (∀ s, dispute «rabbi-eliezer-b-hyrcanus» a b s) ↔ a = false ∧ b = false := by
  cases a <;> cases b <;> decide

theorem one_insufficient (s : Bool) :
    ∃ a b, dispute «rabbi-eliezer-b-hyrcanus» a b s ∧
      ¬dispute «rabbi-eliezer-b-hyrcanus» a b (!s) := by
  cases s
  · exact ⟨true,false,by decide⟩
  · exact ⟨false,true,by decide⟩

end Talmud.SurplusCases
