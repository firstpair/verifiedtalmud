import VerifiedTalmud.Catalog

namespace Talmud.PartitionSupport
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 9:1:10.
MODELING: Jeremiah’s question on partition. Contrast continued support with a proposed assimilation to a sale. No conclusion about actual third-party sales. -/

def rule (p : Person) (divided : Prop) (support : Prop) := p=«rabbi-yirmeyah» ∧ (divided → support)

def analogy (divided : Prop) (sold : Prop) := divided → sold

def saleEffect (sold : Prop) (support : Prop) := sold → ¬support

theorem rejectAssimilation (divided : Prop) (sold : Prop) (support : Prop) : rule «rabbi-yirmeyah» divided support → divided → saleEffect sold support → ¬analogy divided sold := by
  unfold rule analogy saleEffect at *
  grind

theorem twoPremises (divided : Prop) (sold : Prop) (support : Prop) : analogy divided sold → saleEffect sold support → rule «rabbi-yirmeyah» divided support → ¬divided := by
  unfold rule analogy saleEffect at *
  grind

end Talmud.PartitionSupport
