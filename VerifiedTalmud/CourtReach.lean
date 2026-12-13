import VerifiedTalmud.Catalog

namespace Talmud.CourtReach
open Catalog

/- SOURCE: Gittin 36b:7–8.
MODELING: Use Shmuel's restriction and test the proposed limitation on Hillel's enactment to courts with power to divest. Permanent denotes continuing force across generations. -/

def court (p : Person) (sura : Prop) (nehardea : Prop) := p=«shmuel-(amora)» ∧ (sura ∨ nehardea)

def proposal (p : Person) (power : Prop) (permanent : Prop) := p=Person.hillel ∧ permanent ∧ power

theorem compatibleLimits (sura : Prop) (nehardea : Prop) (power : Prop) (permanent : Prop) : permanent → ((proposal Person.hillel power permanent → court «shmuel-(amora)» sura nehardea) ↔ (power → sura ∨ nehardea)) := by
  unfold court proposal at *
  grind

theorem outsideCourts (sura : Prop) (nehardea : Prop) (power : Prop) : ¬court «shmuel-(amora)» sura nehardea → ¬power → ¬proposal Person.hillel power True ∧ ¬proposal Person.hillel power False := by
  unfold court proposal at *
  grind

end Talmud.CourtReach
