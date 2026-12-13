import VerifiedTalmud.Catalog

namespace Talmud.SevenDayChallenge
open Catalog

/- SOURCE: Jerusalem Talmud Sukkah 3:11:3.
MODELING: Number festival days from one. Compare Jonah's unrestricted first-day geographic scope with the seven-day Jerusalem clause. These mark textual coverage only, not Sabbath rulings. -/

def take (p : Person) (day : Nat) := p=«rabbi-yonah» ∧ day=1

def rejoice (p : Person) (day : Nat) (jerusalem : Prop) := p=«rabbi-yonah» ∧ jerusalem ∧ 1≤day ∧ day≤7

theorem independentFirstDay (day : Nat) (jerusalem : Prop) : take «rabbi-yonah» day ∧ ¬rejoice «rabbi-yonah» day jerusalem ↔ day=1 ∧ ¬jerusalem := by
  unfold take rejoice at *
  grind

theorem laterSabbath (day : Nat) (jerusalem : Prop) : 1<day → day≤7 → ¬take «rabbi-yonah» day ∧ (rejoice «rabbi-yonah» day jerusalem ↔ jerusalem) := by
  unfold take rejoice at *
  grind

end Talmud.SevenDayChallenge
