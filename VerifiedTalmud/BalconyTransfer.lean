import VerifiedTalmud.Catalog

namespace Talmud.BalconyTransfer
open Catalog

/- SOURCE: Shabbat 96a:5–6.
MODELING: Use two configurations and two modes in the Mishnah. Treat exempt as exclusion of liability without deciding permission. -/

def table (sameSide : Prop) (passing : Prop) (liable : Prop) := (sameSide ∧ passing → liable) ∧ (¬passing → ¬liable) ∧ (¬sameSide → ¬liable)

theorem liabilityIdentifiesBoth (sameSide : Prop) (passing : Prop) (liable : Prop) : table sameSide passing liable → liable → passing ∧ sameSide := by
  unfold table at *
  grind

theorem configurationSensitivity (sameSide : Prop) (passing : Prop) (liable : Prop) : table sameSide passing liable → ∀ b : Prop, table (¬sameSide) passing b → (¬(liable ↔ b) ↔ passing) := by
  unfold table at *
  grind

end Talmud.BalconyTransfer
