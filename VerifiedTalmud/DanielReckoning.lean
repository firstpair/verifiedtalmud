import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.DanielReckoning
open Catalog

/- SOURCE: Megillah 12a:2.
MODELING: Rava infers prior error from Daniel’s renewed calculation. Compare the inference with a hypothetical model allowing independent checking as another reason. -/

def reading (p : Person) (reconsidered : Prop) (error : Prop) := p=rava ∧ (reconsidered → error)

def alternative (reconsidered : Prop) (error : Prop) (checking : Prop) := reconsidered → error ∨ checking

def attribution2 : List String := ["אמר", "רבא", "אף", "דניאל", "טעה", "בהאי", "חושבנא", "דכתיב", "(דניאל", "ט,", "ב)", "בשנת", "אחת", "למלכו", "אני", "דניאל", "בינותי", "בספרים", "מדקאמר", "בינותי", "מכלל", "דטעה"]

def participant (p : Person) : Bool :=
  if p = «daniel» then decide ((attribution2.drop 2).take 2 = ["אף", "דניאל"]) else
  false

theorem countermodel (reconsidered : Prop) (error : Prop) (checking : Prop) : (participant «daniel» = true) ∧
    (alternative reconsidered error checking ∧ ¬reading rava reconsidered error ↔ reconsidered ∧ checking ∧ ¬error) := by
  refine ⟨by decide, ?_⟩
  unfold reading alternative at *
  grind

theorem excludingAlternative (reconsidered : Prop) (error : Prop) (checking : Prop) : (participant «daniel» = true) ∧
    (¬checking → (reading rava reconsidered error ↔ alternative reconsidered error checking)) := by
  refine ⟨by decide, ?_⟩
  unfold reading alternative at *
  grind

end Talmud.DanielReckoning
