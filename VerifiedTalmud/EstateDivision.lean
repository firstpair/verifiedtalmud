import VerifiedTalmud.Catalog

namespace Talmud.EstateDivision
open Catalog

/- SOURCE: Bava Batra 158a:1–2.
MODELING: Use twice the husband-side award for exact halves. Compare equal division with possession of the marriage settlement on his side and the returning property on hers. -/

def estateDivision (settlement : Nat) (returning : Nat) := settlement+returning<2*settlement

theorem criterion (settlement : Nat) (returning : Nat) : estateDivision settlement returning ↔ returning<settlement := by
  unfold estateDivision at *
  grind

theorem consequence (settlement : Nat) (returning : Nat) : ¬estateDivision settlement returning ∧ ¬estateDivision returning settlement ↔ settlement=returning := by
  unfold estateDivision at *
  grind

end Talmud.EstateDivision
