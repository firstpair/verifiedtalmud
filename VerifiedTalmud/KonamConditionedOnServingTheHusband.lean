import VerifiedTalmud.Catalog
/-! 89b:4–5. The first flag says we follow Rabbi Natan (the Tanna Rabbi Natan the Babylonian), the second that the condition concerns an act she owes her husband. Rabbi Natan says he does not annul, the Sages that he does. The baraita gives two vows conditioned on what she owes him: serving him and marital relations. The number counts those he may annul: both for the Sages, neither for Rabbi Natan. -/
namespace Talmud.KonamConditionedOnServingTheHusband
open Catalog

def paragraph4 : List String := ["גמ׳", "תניא", "שאיני", "נהנית", "לאבא", "ולאביך", "אם", "אני", "עושה", "לפיך", "ר'", "נתן", "אומר", "לא", "יפר", "וחכ\"א", "יפר"]
def paragraph5 : List String := ["נטולה", "אני", "מן", "היהודים", "אם", "משמשתך", "ר'", "נתן", "אומר", "לא", "יפר", "וחכ\"א", "יפר"]

def words : List String := paragraph4 ++ paragraph5
abbrev husbandAnnuls (natanView obligatedAct : Bool) : Bool := !(natanView && obligatedAct)
abbrev annullable (natanView : Bool) : Nat := if natanView then 0 else 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-natan-habavli» then decide ((words.drop 10).take 5 = ["ר'", "נתן", "אומר", "לא", "יפר"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 2).take 8 = ["שאיני", "נהנית", "לאבא", "ולאביך", "אם", "אני", "עושה", "לפיך"]) ∧
    (husbandAnnuls false o = true ∧ husbandAnnuls true true = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence  :
    (inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 17).take 6 = ["נטולה", "אני", "מן", "היהודים", "אם", "משמשתך"]) ∧
    (annullable false = 2 ∧ annullable true = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KonamConditionedOnServingTheHusband
