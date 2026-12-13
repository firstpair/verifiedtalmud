import VerifiedTalmud.Catalog

namespace Talmud.TwoDenials
open Catalog

/- SOURCE: Keritot 11b:6–7.
MODELING: Meir on denial by the person accused. Restrict counts to one or two positive witnesses without opposing testimony. English paragraphs five and six follow an omitted Hebrew chapter closing. -/

def liable (p : Person) (witnesses : Nat) := p=«rabbi-meir» ∧ (witnesses=2)

theorem criterion (witnesses : Nat) : ¬liable «rabbi-meir» witnesses ∧ liable «rabbi-meir» (witnesses+1) ↔ witnesses=1 := by
  unfold liable at *
  grind

theorem consequence (witnesses : Nat) (h : liable «rabbi-meir» witnesses) : ¬liable «rabbi-meir» (witnesses-1) := by
  unfold liable at *
  grind

end Talmud.TwoDenials
