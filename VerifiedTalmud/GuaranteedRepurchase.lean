import VerifiedTalmud.Catalog

namespace Talmud.GuaranteedRepurchase
open Catalog

/- SOURCE: Gittin 58a:22.
MODELING: For a purchase first from the sicarius, compare the two tests for the original owner's subsequent transfer. Assume no other obstacles and read the explicit guarantee as sufficient with the deed. -/

def ravTest (p : Person) (deed : Prop) := p=rav ∧ deed

def shmuelTest (p : Person) (deed : Prop) (warranty : Prop) := p=«shmuel-(amora)» ∧ deed ∧ warranty

theorem disputedDeed (deed : Prop) (warranty : Prop) : ¬(ravTest rav deed ↔ shmuelTest «shmuel-(amora)» deed warranty) ↔ deed ∧ ¬warranty := by
  unfold ravTest shmuelTest at *
  grind

theorem limitsOfWarranty (deed : Prop) (warranty : Prop) : (shmuelTest «shmuel-(amora)» deed True ↔ ravTest rav deed) ∧ (¬ravTest rav deed → ¬shmuelTest «shmuel-(amora)» deed warranty) := by
  unfold ravTest shmuelTest at *
  grind

end Talmud.GuaranteedRepurchase
