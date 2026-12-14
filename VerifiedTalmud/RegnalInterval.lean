import VerifiedTalmud.Catalog

namespace Talmud.RegnalInterval
open Catalog

/- SOURCE: Sanhedrin 101a:17.
MODELING: Take the two numbers in Akiva's quotation of Manasseh's reign as exact years on an idealized scale. Ignore accession fractions and draw no conclusion from the unfinished quotation. -/

def record (p : Person) (start : Nat) (years : Nat) := p=Person.akiva ∧ start=12 ∧ years=55

def within (start : Nat) (years : Nat) (age : Nat) := start≤age ∧ age<start+years

theorem lastCompletedAge (start : Nat) (years : Nat) (age : Nat) : record Person.akiva start years → (within start years age ↔ 12≤age ∧ age≤66) := by
  unfold record within at *
  grind

theorem majorityOfReign (start : Nat) (years : Nat) (age : Nat) : record Person.akiva start years → within start years age → (start+years-age<age-start ↔ 40≤age) := by
  unfold record within at *
  grind

end Talmud.RegnalInterval
