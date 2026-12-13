import VerifiedTalmud.Catalog

namespace Talmud.PairedShavings
open Catalog

/- SOURCE: Nazir 60b:5–10.
MODELING: Shimon ben Yohai gives several distinct obstacles to combining shavings. Agreement of purpose, position relative to blood, and position relative to immersion are necessary tests only. -/

def clears (p : Person) (purpose blood bath : Prop) := p=«shimon-bar-yochai» ∧ purpose ∧ blood ∧ bath

theorem timing (b i : Prop) : ¬clears «shimon-bar-yochai» True b i ↔ ¬b ∨ ¬i := by
  unfold clears at *
  grind

theorem switch (p b : Prop) : clears «shimon-bar-yochai» p b True ∧ ¬clears «shimon-bar-yochai» p b False ↔ p ∧ b := by
  unfold clears at *
  grind

end Talmud.PairedShavings
