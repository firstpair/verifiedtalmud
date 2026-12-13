import VerifiedTalmud.Catalog

namespace Talmud.OrphansAndScholars
open Catalog

/- SOURCE: Bava Batra 8a:16.
MODELING: Compare Yohanan's exemption for scholars with Pappa's assessment of benefiting orphans. Treat benefit in the specified security projects as a separate premise. -/

def exempt (p : Person) (scholar : Prop) (assessed : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (scholar → ¬assessed)

def general (p : Person) (orphan : Prop) (benefits : Prop) (assessed : Prop) := p=«rav-pappa» ∧ (orphan ∧ benefits → assessed)

theorem crossClassification (orphan : Prop) (scholar : Prop) (benefits : Prop) (assessed : Prop) : exempt «rabbi-yochanan-b-napacha» scholar assessed → general «rav-pappa» orphan benefits assessed → orphan → scholar → ¬benefits := by
  unfold exempt general at *
  grind

theorem paymentCannotImplyOrphanhood (scholar : Prop) (benefits : Prop) (assessed : Prop) : ¬scholar → assessed → exempt «rabbi-yochanan-b-napacha» scholar assessed ∧ general «rav-pappa» True benefits assessed ∧ general «rav-pappa» False benefits assessed := by
  unfold exempt general at *
  grind

end Talmud.OrphansAndScholars
