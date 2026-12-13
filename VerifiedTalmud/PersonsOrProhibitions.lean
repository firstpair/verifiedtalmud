import VerifiedTalmud.Catalog

namespace Talmud.PersonsOrProhibitions
open Catalog

/- SOURCE: Keritot 15a:10–12.
MODELING: Countermodel to the proposed inference. Compare counting once per person and counting once per distinct person and category in the two homogeneous examples. -/

def byPerson (persons kinds : Nat) := persons*kinds

theorem agreementOnPremise (persons : Nat) : byPerson persons 1=persons := by
  unfold byPerson at *
  grind

theorem failedTransfer (kinds : Nat) : 1<kinds → byPerson 5 1=5 ∧ 1<byPerson 1 kinds ∧ byPerson 1 3=3 := by
  unfold byPerson at *
  grind

end Talmud.PersonsOrProhibitions
