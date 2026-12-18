import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.TwoRitesNeeded
open Catalog

/- SOURCE: Berakhot 47b:12.
MODELING: Use Yohanan's two prerequisites as necessities only. Exclude additional grounds from the analysis. -/

def both (p : Person) (first : Prop) (second : Prop) (accepted : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (accepted → first ∧ second)

def one (first : Prop) (accepted : Prop) := accepted → first

def attribution12 : List String := ["והנכרי", "אין", "מזמנין", "עליו:", "פשיטא", "הכא", "במאי", "עסקינן", "בגר", "שמל", "ולא", "טבל", "דאמר", "רבי", "זירא", "א\"ר", "יוחנן", "לעולם", "אינו", "גר", "עד", "שימול", "ויטבול", "וכמה", "דלא", "טבל", "נכרי", "הוא:"]

def participant (p : Person) : Bool :=
  if p = «rav-zera» then decide ((attribution12.drop 13).take 2 = ["רבי", "זירא"]) else
  false

theorem exposedGap (first : Prop) (second : Prop) (accepted : Prop) : (participant «rav-zera» = true) ∧
    (one first accepted ∧ ¬both «rabbi-yochanan-b-napacha» first second accepted ↔ accepted ∧ first ∧ ¬second) := by
  refine ⟨by decide, ?_⟩
  unfold both one at *
  grind

theorem converseUndecided (first : Prop) (second : Prop) : (participant «rav-zera» = true) ∧
    (first → second → both «rabbi-yochanan-b-napacha» first second True ∧ both «rabbi-yochanan-b-napacha» first second False) := by
  refine ⟨by decide, ?_⟩
  unfold both at *
  grind

end Talmud.TwoRitesNeeded
