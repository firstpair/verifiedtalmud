import VerifiedTalmud.Catalog

namespace Talmud.OverseasEvidence
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 15:10:1–2.
MODELING: Restrict to the son born overseas. Follow Ila’s answer that even Akiva agrees with Tarfon about partial credence. Use the order in the Hebrew second case and exclude simultaneous events. -/

def partialCase (reader p : Person) (husband child : Nat) := reader=«rabbi-ila-jerusalem» ∧ (p=«rabbi-tarfon» ∨ p=Person.akiva) ∧ husband<child

theorem agree (h c : Nat) : partialCase «rabbi-ila-jerusalem» «rabbi-tarfon» h c ↔ partialCase «rabbi-ila-jerusalem» Person.akiva h c := by
  unfold partialCase at *
  grind

theorem reverse (h c : Nat) (k : h≠c) : partialCase «rabbi-ila-jerusalem» Person.akiva h c ↔ ¬partialCase «rabbi-ila-jerusalem» «rabbi-tarfon» c h := by
  unfold partialCase at *
  grind

end Talmud.OverseasEvidence
