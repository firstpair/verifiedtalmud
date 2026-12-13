import VerifiedTalmud.Catalog

namespace Talmud.PartnerOccupancy
open Catalog

/- SOURCE: Bava Batra 42b:1–4.
MODELING: The first resolution of Shmuel’s statements contrasts occupancy of the whole and of half. Both orientations are transmitted. The separate divisibility interpretation is outside this test. -/

def presumption (p : Person) (whole : Prop) (favorable : Prop) := p=«shmuel-(amora)» ∧ (whole ↔ favorable)

theorem criterion (whole : Prop) (favorable : Prop) : presumption «shmuel-(amora)» whole favorable ↔ ¬presumption «shmuel-(amora)» whole (¬favorable) := by
  unfold presumption at *
  grind

theorem consequence (whole : Prop) (favorable : Prop) : ¬(presumption «shmuel-(amora)» whole favorable ∧ presumption «shmuel-(amora)» (¬whole) favorable) := by
  unfold presumption at *
  grind

end Talmud.PartnerOccupancy
