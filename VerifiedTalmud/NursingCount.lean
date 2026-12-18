import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.NursingCount
open Catalog
set_option autoImplicit false

def lookback (p : Person) (t h : Nat) := p=«rabbi-meir» ∧ h=0 ∨ p=«rabbi-yehudah-b-ilai» ∧ h=min t 24

def attribution1 : List String := ["שופעות", "דם", "ובאות", "דיין", "כל", "ימי", "עיבורן", "ודיין", "כל", "ימי", "מניקותן", "דברי", "ר\"מ", "רבי", "יוסי", "ור'", "יהודה", "ורבי", "שמעון", "אומרים", "לא", "אמרו", "דיין", "שעתן", "אלא", "בראייה", "ראשונה", "אבל", "בשניה", "מטמאה", "מעת", "לעת", "ומפקידה", "לפקידה"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((attribution1.drop 13).take 4 = ["רבי", "יוסי", "ור'", "יהודה"]) else
  if p = «shimon-bar-yochai» then decide ((attribution1.drop 17).take 3 = ["ורבי", "שמעון", "אומרים"]) else
  false

theorem matchTime (t h : Nat) : (participant «rabbi-yose-b-chalafta» = true ∧
     participant «shimon-bar-yochai» = true) ∧
    ((lookback «rabbi-meir» t h ∧ lookback «rabbi-yehudah-b-ilai» t h) ↔ t=0 ∧ h=0) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold lookback at *
  grind

theorem extension (t h k : Nat) (x : lookback «rabbi-yehudah-b-ilai» t h) : (participant «rabbi-yose-b-chalafta» = true ∧
     participant «shimon-bar-yochai» = true) ∧
    ((lookback «rabbi-yehudah-b-ilai» (t+k) h ↔ k=0 ∨ 24≤t) ∧ h≤24) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold lookback at *
  grind

end Talmud.NursingCount
