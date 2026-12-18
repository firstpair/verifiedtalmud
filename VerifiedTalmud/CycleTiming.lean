import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.CycleTiming
open Catalog

/- SOURCE: Niddah 4b:16–17.
MODELING: Restrict to the fixed-cycle rationale alone. Rabbi Dosa's unqualified wording is compared with the sages' proposed agreement at the expected time. -/

def dosa (p : Person) (fixedCycle : Prop) := p=«rabbi-dosa» ∧ fixedCycle

def sages (fixedCycle : Prop) (onTime : Prop) := fixedCycle ∧ onTime

def attribution16 : List String := ["כל", "אשה", "שיש", "לה", "וסת", "[וכו']", "לימא", "מתני'", "ר'", "דוסא", "היא", "ולא", "רבנן", "דתניא", "ר\"א", "אומר", "ארבע", "נשים", "דיין", "שעתן", "בתולה", "מעוברת", "מניקה", "וזקנה", "ר'", "דוסא", "אומר", "כל", "אשה", "שיש", "לה", "וסת", "דיה", "שעתה"]

def participant (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((attribution16.drop 14).take 1 = ["ר\"א"]) else
  false

theorem offSchedule (fixedCycle : Prop) (onTime : Prop) : (participant «rabbi-eliezer-b-hyrcanus» = true) ∧
    (¬(dosa «rabbi-dosa» fixedCycle ↔ sages fixedCycle onTime) ↔ fixedCycle ∧ ¬onTime) := by
  refine ⟨by decide, ?_⟩
  unfold dosa sages at *
  grind

theorem anonymousTeaching (fixedCycle : Prop) (onTime : Prop) : (participant «rabbi-eliezer-b-hyrcanus» = true) ∧
    (onTime → (dosa «rabbi-dosa» fixedCycle ↔ sages fixedCycle onTime)) := by
  refine ⟨by decide, ?_⟩
  unfold dosa sages at *
  grind

end Talmud.CycleTiming
