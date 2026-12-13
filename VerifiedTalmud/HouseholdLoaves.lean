import VerifiedTalmud.Catalog

namespace Talmud.HouseholdLoaves
open Catalog

/- SOURCE: Beitzah 21b:15.
MODELING: Compare two possible scopes for the family’s restraint on thick loaves. An observation at home is consistent with both, whereas the public permission in the response discriminates. Gamliel reports the conduct, the interlocutors supply the permission. -/

def explains (p : Person) (universal homeObserved publicPermission : Prop) :=
 p=«rabban-gamliel» ∧ homeObserved ∧ (universal → ¬publicPermission)

theorem separates (a : Prop) : explains «rabban-gamliel» False True a ∧ ¬explains «rabban-gamliel» True True a ↔ a := by
  unfold explains at *
  grind

theorem possible (s : Prop) : ∃ publicPermission, explains «rabban-gamliel» s True publicPermission := by
  exact ⟨False,rfl, trivial,fun _ x => x⟩

end Talmud.HouseholdLoaves
