import VerifiedTalmud.Catalog

namespace Talmud.EqualRank
open Catalog

/- SOURCE: Yoma 83b:1–2.
MODELING: Use two ordered ranks only. Compare the initial greater-severity inference to the imperforate-pot case, without deciding same-rank priorities. -/

def ranks (movement : Nat) (rabbinic : Nat) (scriptural : Nat) := movement=rabbinic ∧ rabbinic<scriptural

def initial (produce : Nat) (scriptural : Nat) := produce=scriptural

def container (produce : Nat) (rabbinic : Nat) := produce=rabbinic

theorem initialComparison (movement : Nat) (produce : Nat) (rabbinic : Nat) (scriptural : Nat) : ranks movement rabbinic scriptural → initial produce scriptural → movement<produce := by
  unfold ranks initial at *
  grind

theorem lossOfStrictness (movement : Nat) (produce : Nat) (rabbinic : Nat) (scriptural : Nat) : ranks movement rabbinic scriptural → initial produce scriptural ∨ container produce rabbinic → (¬movement<produce ↔ container produce rabbinic) := by
  unfold ranks initial container at *
  grind

end Talmud.EqualRank
