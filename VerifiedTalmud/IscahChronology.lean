import VerifiedTalmud.Catalog

namespace Talmud.IscahChronology
open Catalog

/- SOURCE: Sanhedrin 69b:12–14.
MODELING: Under the Iscah identification use contemporaneous ages. Separate the proposed two year priority from the objection that listing may instead reflect wisdom. -/

def ageGap (p : Person) (abraham : Nat) (sarah : Nat) := p=«iscah» ∧ abraham=sarah+10

def proposal (p : Person) (abraham : Nat) (haranValue : Nat) := p=«haran» ∧ abraham=haranValue+2

theorem eightYears (abraham : Nat) (haranValue : Nat) (sarah : Nat) : ageGap «iscah» abraham sarah → (proposal «haran» abraham haranValue ↔ haranValue=sarah+8) := by
  unfold ageGap proposal at *
  grind

theorem wisdomAlternative (abraham : Nat) (haranValue : Nat) (sarah : Nat) : ageGap «iscah» abraham sarah → abraham<haranValue → sarah+10<haranValue := by
  unfold ageGap at *
  grind

end Talmud.IscahChronology
