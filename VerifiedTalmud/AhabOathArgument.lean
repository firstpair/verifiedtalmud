import VerifiedTalmud.Catalog

namespace Talmud.AhabOathArgument
open Catalog

/- SOURCE: Megillah 11a:23.
MODELING: Project the baraita's Ahab argument onto an arbitrary kingdom. Take the exhaustive search report to supply an oath from every kingdom, and accept the proposed jurisdiction premise conditionally. -/

def power (p : Person) (sworn : Prop) (realm : Prop) := p=«ahab» ∧ (sworn → realm)

def search (sworn : Prop) (universal : Prop) := universal → sworn

theorem arbitraryKingdom (sworn : Prop) (realm : Prop) (universal : Prop) : power «ahab» sworn realm → search sworn universal → ¬realm → ¬universal := by
  unfold power search at *
  grind

theorem dependenceOnJurisdiction (sworn : Prop) (realm : Prop) (universal : Prop) : sworn → ¬realm → search sworn universal ∧ ¬power «ahab» sworn realm := by
  unfold power search at *
  grind

end Talmud.AhabOathArgument
