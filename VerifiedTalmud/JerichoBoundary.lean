import VerifiedTalmud.Catalog

namespace Talmud.JerichoBoundary
open Catalog

/- SOURCE: Jerusalem Talmud Nedarim 7:6:1–2.
MODELING: Represent Joshua’s position in Yudan bar Shalom’s explanation of the two Jericho verses. Distinguish core and suburb from the wider domain. -/

def consistent (who : Person) (inside suburb : Prop) := who=«joshua» ∧ (inside ∨ suburb) ∧ ¬inside

theorem only (i s : Prop) : consistent «joshua» i s ↔ s ∧ ¬i := by
  unfold consistent at *
  grind

theorem outside (i : Prop) : ¬consistent «joshua» i False := by
  unfold consistent at *
  grind

end Talmud.JerichoBoundary
