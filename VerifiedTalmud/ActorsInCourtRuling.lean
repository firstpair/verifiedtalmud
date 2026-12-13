import VerifiedTalmud.Catalog

namespace Talmud.ActorsInCourtRuling
open Catalog

/- SOURCE: Horayot 3a:3–5.
MODELING: Test the suggested inference in this exchange before later alternatives. Treat the three candidate actors as exhaustive. Exemption is Rabbi Meir's reported judgment, liability the opposing account, so both reports can coexist. -/

def report (p : Person) (exempt : Prop) (liable : Prop) := p=«rabbi-meir» ∧ exempt ∧ liable

def candidates (court : Prop) (majority : Prop) (minority : Prop) := court ∨ majority ∨ minority

def objections (court : Prop) (majority : Prop) (exempt : Prop) (liable : Prop) := (court → ¬liable) ∧ (majority → ¬exempt)

theorem remainingActor (court : Prop) (majority : Prop) (minority : Prop) (exempt : Prop) (liable : Prop) : report «rabbi-meir» exempt liable → candidates court majority minority → objections court majority exempt liable → minority ∧ ¬court ∧ ¬majority := by
  unfold report candidates objections at *
  grind

theorem needForBothObjections (exempt : Prop) (liable : Prop) : report «rabbi-meir» exempt liable → candidates True False False ∧ (False → ¬exempt) ∧ ¬objections True False exempt liable := by
  unfold report candidates objections at *
  grind

end Talmud.ActorsInCourtRuling
