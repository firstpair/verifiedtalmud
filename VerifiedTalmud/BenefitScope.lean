import VerifiedTalmud.Catalog

namespace Talmud.BenefitScope
open Catalog

/- SOURCE: Jerusalem Talmud Avodah Zarah 2:6:1.
MODELING: The three goods share a food restriction. Distinguish benefit without consumption from consumption itself. Treat each proposed transaction as involving at least one of the listed goods. -/

def blocked (p : Option Person) (eat benefit : Prop) :=
  eat ∨ (p=some «rabbi-meir» ∧ benefit)

theorem gap (e b : Prop) : (blocked (some «rabbi-meir») e b ∧ ¬blocked none e b) ↔ b ∧ ¬e := by
  unfold blocked at *
  grind

theorem inferFood (p : Option Person) (hp : p=none ∨ p=some «rabbi-meir») : (∀ e : Prop, blocked p e True → e) ↔ p=none := by
  constructor
  · intro h; specialize h False; unfold blocked at h; grind
  · unfold blocked; grind

end Talmud.BenefitScope
