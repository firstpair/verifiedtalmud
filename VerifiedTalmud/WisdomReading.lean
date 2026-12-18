import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.WisdomReading
open Catalog

/- SOURCE: Sotah 13b:17–18.
MODELING: Take the physical evidence about Moses as excluding loss of mobility, and compare the alternative about words of Torah under a two-reading restriction. -/

def loss (p : Person) (physicallyAble : Prop) (teachingAble : Prop) := p=«moses» ∧ (¬physicallyAble ∨ ¬teachingAble)

def attribution18 : List String := ["א\"ר", "שמואל", "בר", "נחמני", "א\"ר", "יונתן", "לצאת", "ולבוא", "בדברי", "תורה", "מלמד", "שנסתתמו", "ממנו", "שערי", "חכמה"]

def participant (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-nahmani» then decide ((attribution18.drop 1).take 3 = ["שמואל", "בר", "נחמני"]) else
  if p = «rabbi-yonatan-reported-by-shmuel-bar-nahmani» then decide ((attribution18.drop 5).take 1 = ["יונתן"]) else
  false

theorem remainingReading (physicallyAble : Prop) (teachingAble : Prop) : (participant «rabbi-shmuel-b-nahmani» = true ∧
     participant «rabbi-yonatan-reported-by-shmuel-bar-nahmani» = true) ∧
    (physicallyAble → (loss «moses» physicallyAble teachingAble ↔ ¬teachingAble)) := by
  refine ⟨by decide, ?_⟩
  unfold loss at *
  grind

theorem independentCapacities  : (participant «rabbi-shmuel-b-nahmani» = true ∧
     participant «rabbi-yonatan-reported-by-shmuel-bar-nahmani» = true) ∧
    (loss «moses» False True ∧ ¬loss «moses» True True) := by
  refine ⟨by decide, ?_⟩
  unfold loss at *
  grind

end Talmud.WisdomReading
