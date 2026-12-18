import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SingleWitness
open Catalog

/- SOURCE: Sanhedrin 57b:2–4.
MODELING: Yehuda derives separate one-judge and one-witness minima in the quoted tradition. Treat the numbers as role counts, not a requirement that distinct people occupy them. -/

def singleWitness (p : Person) (judges : Nat) (witnesses : Nat) := p=«rav-yehudah-b-yechezkel» ∧ (1≤judges ∧ 1≤witnesses)

def attribution2 : List String := ["אשכח", "ר'", "יעקב", "בר", "אחא", "דהוה", "כתיב", "בספר", "אגדתא", "דבי", "רב", "בן", "נח", "נהרג", "בדיין", "א'", "ובעד", "אחד", "שלא", "בהתראה", "מפי", "איש", "ולא", "מפי", "אשה", "ואפילו", "קרוב", "משום", "רבי", "ישמעאל", "אמרו", "אף", "על", "העוברין"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yaakov-b-acha» then decide ((attribution2.drop 2).take 3 = ["יעקב", "בר", "אחא"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((attribution2.drop 28).take 2 = ["רבי", "ישמעאל"]) else
  false

theorem criterion (judges : Nat) (witnesses : Nat) (h : singleWitness «rav-yehudah-b-yechezkel» judges witnesses) : (participant «rabbi-yaakov-b-acha» = true ∧
     participant «rabbi-yishmael-b-elisha» = true) ∧
    (2≤judges+witnesses) := by
  refine ⟨by decide, ?_⟩
  unfold singleWitness at *
  grind

theorem consequence (judges : Nat) (witnesses : Nat) (h : singleWitness «rav-yehudah-b-yechezkel» judges witnesses) (k : judges+witnesses=2) : (participant «rabbi-yaakov-b-acha» = true ∧
     participant «rabbi-yishmael-b-elisha» = true) ∧
    (judges=1 ∧ witnesses=1) := by
  refine ⟨by decide, ?_⟩
  unfold singleWitness at *
  grind

end Talmud.SingleWitness
