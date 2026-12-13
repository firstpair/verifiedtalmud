import VerifiedTalmud.Catalog

namespace Talmud.LaterSurety
open Catalog

/- SOURCE: Jerusalem Talmud Bava Batra 10:10:1.
MODELING: Restrict the collection comparison to the guarantee after the witnesses. Treat collection from free assets as capped by the outstanding amount. Ben Nannas’s reliance explanation is a separate issue from the available amount. -/

def collected (p : Person) (debt free : Nat) :=
  if p = «rabbi-yishmael-b-elisha» then min debt free else 0
def reliance (p : Person) (before trusted : Prop) :=
  p = «rabbi-shimon-b-nannas» ∧ before ∧ trusted

theorem visible (d f : Nat) :
    collected «rabbi-yishmael-b-elisha» d f ≠ collected «rabbi-shimon-b-nannas» d f
      ↔ 0 < d ∧ 0 < f := by
  have h : «rabbi-shimon-b-nannas» ≠ «rabbi-yishmael-b-elisha» := by decide
  simp [collected,h]
  <;> omega

theorem marginal (d f k : Nat) :
    collected «rabbi-yishmael-b-elisha» d (f+k) =
    collected «rabbi-yishmael-b-elisha» d f + min k (d-f) := by
  simp [collected]
  <;> omega

theorem chronology (trusted : Prop) :
    (reliance «rabbi-shimon-b-nannas» True trusted ∧
      ¬reliance «rabbi-shimon-b-nannas» False trusted) ↔ trusted := by
  simp [reliance]

end Talmud.LaterSurety
