import VerifiedTalmud.Catalog

namespace Talmud.RoyalCourtesy
open Catalog

/- SOURCE: Zevachim 102a:12–13.
MODELING: Yannai’s principle and Yohanan’s proof from Elijah’s conduct before Ahab. Treat merit as an independent condition for testing a narrower interpretation. -/

def rule (p : Person) (ruler : Prop) (honored : Prop) := p=«rabbi-yannai» ∧ (ruler → honored)

def exampleRule (p : Person) (ruler : Prop) (honored : Prop) := p=«ahab» ∧ ruler ∧ honored

theorem meritRestriction (ruler : Prop) (honored : Prop) (deserves : Prop) : exampleRule «ahab» ruler honored → ¬deserves → rule «rabbi-yannai» ruler honored ∧ ¬(honored → deserves) := by
  unfold rule exampleRule at *
  grind

theorem distinctForce (ruler : Prop) (honored : Prop) (deserves : Prop) : (ruler ∧ deserves → honored) ∧ ¬rule «rabbi-yannai» ruler honored ↔ ruler ∧ ¬deserves ∧ ¬honored := by
  unfold rule at *
  grind

end Talmud.RoyalCourtesy
