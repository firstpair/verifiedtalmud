import VerifiedTalmud.Catalog

namespace Talmud.QabusaiRecipients
open Catalog

/- SOURCE: Jerusalem Talmud Demai 3:4:7–8.
MODELING: Read Joshua ben Qabusai’s former rule against the conclusion in Hebrew paragraph eight, moved in English to seven. The name is left unlinked because the catalog spelling differs. -/

def old (recipients : Nat) (operators : Nat) := recipients≤operators

def wider (recipients : Nat) (operators : Nat) := 0<operators ∨ recipients=0

theorem singleOperator (recipients : Nat) : wider recipients 1 ∧ ¬old recipients 1 ↔ 1<recipients := by
  unfold old wider at *
  grind

theorem conservativeExtension (recipients : Nat) (operators : Nat) : old recipients operators → wider recipients operators := by
  unfold old wider at *
  grind

end Talmud.QabusaiRecipients
