import VerifiedTalmud.Catalog

namespace Talmud.MessianicClausePosition
open Catalog

/- SOURCE: Zevachim 118b:11–12.
MODELING: Rank the eras in the anonymous and Rabbi's homilies by time. Use strict succession for the historical tests. Both assign a phrase to the messianic period but in different slots. -/

def earlier (firstTemple : Nat) (secondTemple : Nat) (messiah : Nat) := firstTemple<secondTemple ∧ secondTemple<messiah

def rebbi (p : Person) (secondTemple : Nat) (messiah : Nat) (nextWorld : Nat) := p=rabi ∧ secondTemple<messiah ∧ messiah<nextWorld

theorem temporalSeparation (firstTemple : Nat) (secondTemple : Nat) (messiah : Nat) (nextWorld : Nat) : earlier firstTemple secondTemple messiah → rebbi rabi secondTemple messiah nextWorld → firstTemple+3≤nextWorld := by
  unfold earlier rebbi at *
  grind

theorem noCommonLastSlot (secondTemple : Nat) (messiah : Nat) (nextWorld : Nat) : rebbi rabi secondTemple messiah nextWorld → ∀ t : Nat, t=messiah → t≠nextWorld := by
  unfold rebbi at *
  grind

end Talmud.MessianicClausePosition
