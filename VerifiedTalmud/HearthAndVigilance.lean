import VerifiedTalmud.Catalog

namespace Talmud.HearthAndVigilance
open Catalog

/- SOURCE: Shabbat 20a:5.
MODELING: Use the objection to Huna and Hisda’s alternative for the Chamber fire. Sabbath false denotes the preceding period under discussion. -/

def wide (p : Person) (chamber : Prop) := p=«rav-huna» ∧ chamber

def narrow (p : Person) (chamber : Prop) (priests : Prop) (sabbath : Prop) := p=«rav-chisda» ∧ chamber ∧ priests ∧ ¬sabbath

theorem excessScope (chamber : Prop) (priests : Prop) (sabbath : Prop) : wide «rav-huna» chamber ∧ ¬narrow «rav-chisda» chamber priests sabbath ↔ chamber ∧ (sabbath ∨ ¬priests) := by
  unfold wide narrow at *
  grind

theorem agreementTest (chamber : Prop) (priests : Prop) (sabbath : Prop) : chamber → ((wide «rav-huna» chamber ↔ narrow «rav-chisda» chamber priests sabbath) ↔ priests ∧ ¬sabbath) := by
  unfold wide narrow at *
  grind

end Talmud.HearthAndVigilance
