import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.TwoTithes
open Catalog

/- SOURCE: Yevamot 74a:6.
MODELING: Represent the proposed two prohibitions by exact lists in a three-category comparison. Produce denotes second tithe of produce and first is the alternative under Meir. -/

def suggested (produce : Prop) (animal : Prop) (first : Prop) := produce ∧ animal ∧ ¬first

def reply (p : Person) (produce : Prop) (animal : Prop) (first : Prop) := p=«rabbi-meir» ∧ produce ∧ first ∧ ¬animal

def attribution6 : List String := ["ת\"ש", "מדתני", "ר'", "חייא", "בר", "רב", "מדפתי", "ערל", "אסור", "בשתי", "מעשרות", "מאי", "לאו", "אחד", "מעשר", "דגן", "ואחד", "מעשר", "בהמה", "הכא", "נמי", "מעשר", "ראשון", "ור'", "מאיר"]

def participant (p : Person) : Bool :=
  if p = «hiyya-b-rav-of-difti» then decide ((attribution6.drop 2).take 5 = ["ר'", "חייא", "בר", "רב", "מדפתי"]) else
  false

theorem competingReadings (produce : Prop) (animal : Prop) (first : Prop) : (participant «hiyya-b-rav-of-difti» = true) ∧
    (suggested produce animal first ∨ reply «rabbi-meir» produce animal first ↔ produce ∧ ¬(animal ↔ first)) := by
  refine ⟨by decide, ?_⟩
  unfold suggested reply at *
  grind

theorem missingInformation  : (participant «hiyya-b-rav-of-difti» = true) ∧
    (suggested True True False ∧ reply «rabbi-meir» True False True ∧ ¬suggested True False True) := by
  refine ⟨by decide, ?_⟩
  unfold suggested reply at *
  grind

end Talmud.TwoTithes
