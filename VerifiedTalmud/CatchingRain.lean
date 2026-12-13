import VerifiedTalmud.Catalog

namespace Talmud.CatchingRain
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 1:1:15.
MODELING: Fix the stated public position and walled airspace. Compare the unrestricted reading of Yohanan with Zeira's active-taking condition reported by Abun. -/

def plain (p : Person) (carried : Prop) := p=«rabbi-yochanan-b-napacha» ∧ carried

def active (p : Person) (carried : Prop) (grabbed : Prop) := p=«rav-zera» ∧ carried ∧ grabbed

theorem passiveReceipt (carried : Prop) (grabbed : Prop) : plain «rabbi-yochanan-b-napacha» carried ∧ ¬active «rav-zera» carried grabbed ↔ carried ∧ ¬grabbed := by
  unfold plain active at *
  grind

theorem changingTheMode (carried : Prop) : ¬(active «rav-zera» carried True ↔ active «rav-zera» carried False) ↔ plain «rabbi-yochanan-b-napacha» carried := by
  unfold plain active at *
  grind

end Talmud.CatchingRain
