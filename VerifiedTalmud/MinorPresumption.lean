import VerifiedTalmud.Catalog

namespace Talmud.MinorPresumption
open Catalog

/- SOURCE: Bava Metzia 39a:10–12.
MODELING: Reconstruct Rava’s inference from Huna’s exclusion of relatives. Make explicit the assumption that an outsider could not safely be appointed if ordinary possession created presumptive title against a minor. -/

def logic (p : Person) (outsider risk screened : Prop) :=
 p=rava ∧ outsider ∧ (risk → ¬outsider ∨ screened)

theorem infer (r : Prop) (h : logic rava True r False) : ¬r := by
  unfold logic at *
  grind

theorem openCase (r : Prop) : logic rava True r True := by
  unfold logic at *
  grind

end Talmud.MinorPresumption
