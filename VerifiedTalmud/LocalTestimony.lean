import VerifiedTalmud.Catalog

namespace Talmud.LocalTestimony
open Catalog

/- SOURCE: Ketubot 28b:2–5.
MODELING: The account of Rabbi Elazar son of Rabbi Yose distinguishes local allocation practice and inference of lineage. Model the risk of carrying evidence from one place to the other. -/

def judah (p : Person) (alone : Prop) (servant : Prop) (received : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (alone ∧ servant → ¬received)

def yose (p : Person) (alone : Prop) (servant : Prop) (received : Prop) := p=«rabbi-yose-b-chalafta» ∧ (alone ∧ servant → received)

def inference (received : Prop) (upgraded : Prop) := received → upgraded

theorem localIncompatibility (alone : Prop) (servant : Prop) (received : Prop) : ¬(judah «rabbi-yehudah-b-ilai» alone servant received ↔ yose «rabbi-yose-b-chalafta» alone servant received) ↔ alone ∧ servant := by
  unfold judah yose at *
  grind

theorem crossingJurisdictions (alone : Prop) (servant : Prop) (received : Prop) (upgraded : Prop) : yose «rabbi-yose-b-chalafta» alone servant received → inference received upgraded → alone → servant → upgraded ∧ ¬judah «rabbi-yehudah-b-ilai» alone servant received := by
  unfold judah yose inference at *
  grind

end Talmud.LocalTestimony
