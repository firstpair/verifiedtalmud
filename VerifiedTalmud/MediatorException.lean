import VerifiedTalmud.Catalog

namespace Talmud.MediatorException
open Catalog

/- SOURCE: Shabbat 39b:6.
MODELING: Use Yohanan’s reported general principle and the named exception for Akiva’s compromise on cloth scraps. Avoid resolving the parenthesized attribution or extending the exception to other students. -/

def follow (r middle : Person) (compromises scraps : Prop) :=
 r=«rabbi-yochanan-b-napacha» ∧ compromises ∧ ¬(scraps ∧ middle=Person.akiva)

theorem gap (c s : Prop) : c ∧ ¬follow «rabbi-yochanan-b-napacha» Person.akiva c s ↔ c ∧ s := by
  unfold follow at *
  grind

theorem impossible : ¬(∀ s : Prop, follow «rabbi-yochanan-b-napacha» Person.akiva True s) := by
  intro h; have a := h True; unfold follow at a; grind

end Talmud.MediatorException
