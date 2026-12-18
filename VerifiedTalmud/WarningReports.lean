import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.WarningReports
open Catalog
set_option autoImplicit false

def proceed (p : Person) (s : Prop) (w n : Nat) := p=«rabbi-eliezer-b-hyrcanus» ∧ ((s ∨ 0<w) ∧ 2≤n)

def attribution18 : List String := ["מתני'", "דלא", "כי", "האי", "תנא", "דתניא", "רבי", "יוסי", "ברבי", "יהודה", "אומר", "משום", "ר'", "אליעזר", "המקנא", "לאשתו", "מקנא", "ע\"פ", "עד", "אחד", "או", "ע\"פ", "עצמו", "ומשקה", "לה", "על", "פי", "שנים", "השיבו", "חכמים", "לדברי", "רבי", "יוסי", "ברבי", "יהודה", "אין", "לדבר", "סוף"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-yehudah» then decide ((attribution18.drop 6).take 5 = ["רבי", "יוסי", "ברבי", "יהודה", "אומר"]) else
  false

theorem self (s : Prop) (n : Nat) : (participant «rabbi-yose-b-yehudah» = true) ∧
    ((proceed «rabbi-eliezer-b-hyrcanus» s 0 n ∧ ¬proceed «rabbi-eliezer-b-hyrcanus» False 0 n) ↔ s ∧ 2≤n) := by
  refine ⟨by decide, ?_⟩
  unfold proceed at *
  grind

theorem distinction (w n : Nat) (h : 0<w) : (participant «rabbi-yose-b-yehudah» = true) ∧
    ((proceed «rabbi-eliezer-b-hyrcanus» False w n ↔ proceed «rabbi-eliezer-b-hyrcanus» True 0 n) ∧ (¬proceed «rabbi-eliezer-b-hyrcanus» True w n ↔ n<2)) := by
  refine ⟨by decide, ?_⟩
  unfold proceed at *
  grind

end Talmud.WarningReports
