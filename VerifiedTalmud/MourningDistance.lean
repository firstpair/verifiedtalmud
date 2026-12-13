import VerifiedTalmud.Catalog

namespace Talmud.MourningDistance
open Catalog
set_option autoImplicit false

def clap (p : Person) (f n b : Prop) := p=«rabbi-yishmael-b-elisha» ∧ (¬b ∧ (¬f ∨ n))

theorem near (f b : Prop) : (clap «rabbi-yishmael-b-elisha» f True b ∧ ¬clap «rabbi-yishmael-b-elisha» f False b) ↔ f ∧ ¬b := by
  unfold clap at *
  grind

theorem date (n b : Prop) : (clap «rabbi-yishmael-b-elisha» False n b ∧ ¬clap «rabbi-yishmael-b-elisha» True n b) ↔ ¬n ∧ ¬b := by
  unfold clap at *
  grind

end Talmud.MourningDistance
