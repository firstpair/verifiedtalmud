import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.MajorityCoverage
open Catalog

/- SOURCE: Chullin 45a:7.
MODELING: Elazar’s strict majority test expressed in units of area. Use a nonoverlapping partition of the measured opening. -/

def majority (p : Person) (covered : Nat) (total : Nat) := p=«rabbi-elazar-b-pedat» ∧ 2*covered>total

def partitionRule (covered : Nat) (uncovered : Nat) (total : Nat) := total=covered+uncovered

def attribution7 : List String := ["אמר", "רבי", "יצחק", "בר", "נחמני", "לדידי", "מפרשא", "לי", "מיניה", "דרבי", "אלעזר", "מקפלו", "ומניחו", "על", "פי", "הקנה", "אם", "חופה", "את", "רוב", "הקנה", "טרפה", "ואם", "לאו", "כשרה", "אמר", "רב", "פפא", "וסימניך", "נפיא"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yitzhak-b-nahmani» then decide ((attribution7.drop 1).take 4 = ["רבי", "יצחק", "בר", "נחמני"]) else
  if p = «rav-pappa» then decide ((attribution7.drop 26).take 2 = ["רב", "פפא"]) else
  false

theorem complementComparison (covered : Nat) (uncovered : Nat) (total : Nat) : (participant «rabbi-yitzhak-b-nahmani» = true ∧
     participant «rav-pappa» = true) ∧
    (partitionRule covered uncovered total → (majority «rabbi-elazar-b-pedat» covered total ↔ uncovered<covered)) := by
  refine ⟨by decide, ?_⟩
  unfold majority partitionRule at *
  grind

theorem exactTransition (covered : Nat) (uncovered : Nat) (total : Nat) : (participant «rabbi-yitzhak-b-nahmani» = true ∧
     participant «rav-pappa» = true) ∧
    (partitionRule covered uncovered total → (¬majority «rabbi-elazar-b-pedat» covered total ∧ majority «rabbi-elazar-b-pedat» (covered+1) total ↔ uncovered=covered ∨ uncovered=covered+1)) := by
  refine ⟨by decide, ?_⟩
  unfold majority partitionRule at *
  grind

end Talmud.MajorityCoverage
