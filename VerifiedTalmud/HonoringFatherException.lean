import VerifiedTalmud.Catalog

namespace Talmud.HonoringFatherException
open Catalog

/- SOURCE: Pesachim 51a:7.
MODELING: Compare the list of bathing exceptions with Rabbi Yehuda's allowance for the father and its stated extension. Apply each exception by role independently when roles overlap. -/

def common (father : Prop) (mothersHusband : Prop) (fatherInLaw : Prop) (sistersHusband : Prop) := ¬father ∧ ¬mothersHusband ∧ ¬fatherInLaw ∧ ¬sistersHusband

def honor (p : Person) (fatherInLaw : Prop) (sistersHusband : Prop) := p=«rabbi-yehudah-b-ilai» ∧ ¬fatherInLaw ∧ ¬sistersHusband

theorem gainFromHonor (father : Prop) (mothersHusband : Prop) (fatherInLaw : Prop) (sistersHusband : Prop) : honor «rabbi-yehudah-b-ilai» fatherInLaw sistersHusband ∧ ¬common father mothersHusband fatherInLaw sistersHusband ↔ (father ∨ mothersHusband) ∧ ¬fatherInLaw ∧ ¬sistersHusband := by
  unfold common honor at *
  grind

theorem limitsOfExtension (father : Prop) (mothersHusband : Prop) (fatherInLaw : Prop) (sistersHusband : Prop) : ¬honor «rabbi-yehudah-b-ilai» fatherInLaw sistersHusband ∧ ¬common father mothersHusband fatherInLaw sistersHusband ↔ fatherInLaw ∨ sistersHusband := by
  unfold common honor at *
  grind

end Talmud.HonoringFatherException
