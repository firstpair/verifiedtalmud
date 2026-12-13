import VerifiedTalmud.Catalog

namespace Talmud.TrapTimingEvidence
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 1:7:1–2.
MODELING: Test the initial inference from the observed condition and a restriction to locations of ordinary abundance suggested by Yose ben Abun. The latter is modeled conditionally without asserting certainty from location alone. -/

def plain (sprung : Prop) (early : Prop) := sprung → early

def qualified (p : Person) (sprung : Prop) (early : Prop) (commonSite : Prop) := p=«rebbi-yose-b-rebbu-abun» ∧ (sprung ∧ commonSite → early)

theorem missingPremise (sprung : Prop) (early : Prop) (commonSite : Prop) : qualified «rebbi-yose-b-rebbu-abun» sprung early commonSite ∧ ¬plain sprung early ↔ sprung ∧ ¬early ∧ ¬commonSite := by
  unfold plain qualified at *
  grind

theorem residualDoubt (sprung : Prop) (early : Prop) (commonSite : Prop) : qualified «rebbi-yose-b-rebbu-abun» sprung early commonSite → commonSite → ¬early → ¬sprung := by
  unfold qualified at *
  grind

end Talmud.TrapTimingEvidence
