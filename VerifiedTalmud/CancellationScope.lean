import VerifiedTalmud.Catalog

namespace Talmud.CancellationScope
open Catalog

/- SOURCE: Bava Metzia 57a:2–3.
MODELING: Compare Jonah's and Jeremiah's transmissions of Johanan about cancellation, using the Gemara's extension of the first to land. Only the two exempt classes are under review. -/

def wider (p : Person) (sacred : Prop) (land : Prop) := p=«rabbi-yonah» ∧ (sacred ∨ land)

def narrow (p : Person) (land : Prop) := p=«rabbi-yirmeyah» ∧ land

theorem consecratedonlyCase (sacred : Prop) (land : Prop) : wider «rabbi-yonah» sacred land ∧ ¬narrow «rabbi-yirmeyah» land ↔ sacred ∧ ¬land := by
  unfold wider narrow at *
  grind

theorem agreementRegion (sacred : Prop) (land : Prop) : (wider «rabbi-yonah» sacred land ↔ narrow «rabbi-yirmeyah» land) ↔ (sacred → land) := by
  unfold wider narrow at *
  grind

end Talmud.CancellationScope
