import VerifiedTalmud.Catalog

namespace Talmud.BreadPrematurity
open Catalog

/- SOURCE: Menachot 100a:16–18.
MODELING: Rabba’s reconciliation of Zeira’s timing objection distinguishes the preceding night from an earlier daytime placement. Model discrete slots before the due day with one slot for its immediately preceding night. Ignore subsequent entry into that night. -/

def premature (p : Person) (placed : Nat) (due : Nat) := p=«rabbah-b-nachmani» ∧ (placed+1<due)

theorem criterion (placed : Nat) (due : Nat) (h : placed<due) : ¬premature «rabbah-b-nachmani» placed due ↔ placed+1=due := by
  unfold premature at *
  grind

theorem consequence (placed : Nat) (due : Nat) : premature «rabbah-b-nachmani» placed due ∧ ¬premature «rabbah-b-nachmani» (placed+1) due ↔ placed+2=due := by
  unfold premature at *
  grind

end Talmud.BreadPrematurity
