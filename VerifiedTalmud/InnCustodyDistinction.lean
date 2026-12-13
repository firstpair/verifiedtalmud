import VerifiedTalmud.Catalog

namespace Talmud.InnCustodyDistinction
open Catalog

/- SOURCE: Jerusalem Talmud Avodah Zarah 2:1:5.
MODELING: Focus solely on Zeira's reported extension to another person's animal and the ownership exception in the response. Test the proposed bar on returning a hired animal by distinguishing return to its own owner. -/

def broadened (p : Person) (owner : Prop) (other : Prop) := p=«rav-zera» ∧ other ∧ ¬owner

def hiring (rented : Prop) := rented

def returned (rented : Prop) (owner : Prop) := rented ∧ owner

theorem returningAHiredAnimal (rented : Prop) (owner : Prop) (other : Prop) : returned rented owner → hiring rented ∧ ¬broadened «rav-zera» owner other := by
  unfold broadened hiring returned at *
  grind

theorem whatHiringCannotDecide (rented : Prop) : hiring rented → broadened «rav-zera» False True ∧ ¬broadened «rav-zera» True False ∧ returned rented True := by
  unfold broadened hiring returned at *
  grind

end Talmud.InnCustodyDistinction
