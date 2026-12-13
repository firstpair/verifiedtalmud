import VerifiedTalmud.Catalog

namespace Talmud.RecognizedSignatures
open Catalog

/- SOURCE: Ketubot 21b:6.
MODELING: Test Rav Ashi’s possible requirement of spoken evidence against the proposed exemption. Testimony here includes the statement before a single judge. -/

def alternative (p : Person) (testimony : Prop) (validated : Prop) := p=«rav-ashi» ∧ (validated → testimony)

def exemption (recognized : Prop) (testimony : Prop) (validated : Prop) := validated → recognized ∨ testimony

theorem discriminatingCase (recognized : Prop) (testimony : Prop) (validated : Prop) : exemption recognized testimony validated ∧ ¬alternative «rav-ashi» testimony validated ↔ validated ∧ recognized ∧ ¬testimony := by
  unfold alternative exemption at *
  grind

theorem testimonyConcealsTheDifference (recognized : Prop) (testimony : Prop) (validated : Prop) : testimony → validated → alternative «rav-ashi» testimony validated ∧ exemption recognized testimony validated := by
  unfold alternative exemption at *
  grind

end Talmud.RecognizedSignatures
