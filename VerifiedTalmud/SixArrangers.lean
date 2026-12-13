import VerifiedTalmud.Catalog

namespace Talmud.SixArrangers
open Catalog

/- SOURCE: Jerusalem Talmud Yoma 2:4:3.
MODELING: Use Ishmael’s grouping of two per arranger with one additional assignment, compared to Akiva’s three textual pairs. -/

def grouping (p : Person) (parts : Nat) (paired : Nat) (total : Nat) := p=«rabbi-yishmael-b-elisha» ∧ parts=2*paired ∧ total=paired+1

def phrases (p : Person) (total : Nat) := p=Person.akiva ∧ total=2+2+2

theorem equivalentCounts (parts : Nat) (paired : Nat) (total : Nat) : grouping «rabbi-yishmael-b-elisha» parts paired total → (phrases Person.akiva total ↔ parts=10) := by
  unfold grouping phrases at *
  grind

theorem mandatorySupplement (parts : Nat) (paired : Nat) (total : Nat) : grouping «rabbi-yishmael-b-elisha» parts paired total → phrases Person.akiva total → paired=5 ∧ paired<total := by
  unfold grouping phrases at *
  grind

end Talmud.SixArrangers
