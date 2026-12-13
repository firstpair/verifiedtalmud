import VerifiedTalmud.Catalog

namespace Talmud.SinewDistinction
open Catalog
set_option autoImplicit false

def sinew (p : Person) (i b l : Prop) := p=«shmuel-(amora)» ∧ (b ∧ (l ↔ i))

theorem distinction (i b l : Prop) (x : sinew «shmuel-(amora)» i b l) : (¬(b → l) ↔ ¬i) ∧ (l → b) := by
  unfold sinew at *
  grind

theorem switch (i b l : Prop) (x : sinew «shmuel-(amora)» i b l) : sinew «shmuel-(amora)» (¬i) b (¬l) ∧ ¬sinew «shmuel-(amora)» (¬i) b l := by
  unfold sinew at *
  grind

end Talmud.SinewDistinction
