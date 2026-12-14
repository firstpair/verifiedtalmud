import VerifiedTalmud.Catalog

namespace Talmud.LocalPolishing
open Catalog

/- SOURCE: Beitzah 15a:6–7.
MODELING: For black shoes use the Gemara’s common readiness rule under differing local finishing requirements. The first locality is Yehuda’s and the second Yosei’s. -/

def custom (a b : Person) (x y u v : Prop) := a=«rabbi-yehudah-b-ilai» ∧ b=«rabbi-yose-b-chalafta» ∧ (u ↔ ¬x) ∧ (v ↔ ¬y)

theorem recoveringTheCustom (needsA : Prop) (needsB : Prop) (allowedA : Prop) (allowedB : Prop) : custom «rabbi-yehudah-b-ilai» «rabbi-yose-b-chalafta» needsA needsB allowedA allowedB → (allowedA ∧ ¬allowedB ↔ ¬needsA ∧ needsB) := by
  unfold custom at *
  grind

theorem testingACommonLocality (needsA : Prop) (needsB : Prop) (allowedA : Prop) (allowedB : Prop) : custom «rabbi-yehudah-b-ilai» «rabbi-yose-b-chalafta» needsA needsB allowedA allowedB → ((allowedA ↔ allowedB) ↔ (needsA ↔ needsB)) := by
  unfold custom at *
  grind

end Talmud.LocalPolishing
