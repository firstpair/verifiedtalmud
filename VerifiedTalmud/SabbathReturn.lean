import VerifiedTalmud.Catalog

namespace Talmud.SabbathReturn
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 7:4:2–4.
MODELING: Apply disengagement as a qualification of Rav’s repetition rule for Sabbath Grace. Distinguish a corrective formula from full repetition. -/

def repeatFull (p : Person) (forgot disengaged : Prop) := p=rav ∧ forgot ∧ disengaged

theorem gap (a b : Prop) : repeatFull rav a b ∧ ¬repeatFull «shmuel-(amora)» a b ↔ a ∧ b := by
  have ne : «shmuel-(amora)» ≠ rav := by decide
  unfold repeatFull; grind

theorem early (a : Prop) : repeatFull rav a False ↔ repeatFull «shmuel-(amora)» a False := by
  unfold repeatFull at *
  grind

end Talmud.SabbathReturn
