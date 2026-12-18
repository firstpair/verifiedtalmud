import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.WinnowingExpense
open Catalog
set_option autoImplicit false

def adequate (p : Person) (y e : Nat) := p=«rabbi-shimon-b-lakish» ∧ e+2≤y

def attribution11 : List String := ["ת\"ש", "א\"ר", "אבהו", "לדידי", "מפרשא", "לי", "מיניה", "דר'", "יוסי", "בר'", "חנינא", "כל", "שאין", "כונס", "שלו", "רואה", "פני", "החמה", "איתמר", "לוי", "אמר", "שלש", "סאין", "דבי", "רבי", "ינאי", "אמרי", "סאתים", "אמר", "ר\"ל", "סאתים", "שאמרו", "חוץ", "מן", "ההוצאה"]

def participant (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((attribution11.drop 1).take 2 = ["א\"ר", "אבהו"]) else
  if p = «rabbi-yose-b-chanina» then decide ((attribution11.drop 7).take 4 = ["דר'", "יוסי", "בר'", "חנינא"]) else
  if p = «levi-b-sisi» then decide ((attribution11.drop 19).take 1 = ["לוי"]) else
  if p = «the-house-of-rebbi-yanna» then decide ((attribution11.drop 23).take 3 = ["דבי", "רבי", "ינאי"]) else
  false

theorem cost (y e : Nat) : (participant «rabbi-abahu» = true ∧
     participant «rabbi-yose-b-chanina» = true ∧
     participant «levi-b-sisi» = true ∧
     participant «the-house-of-rebbi-yanna» = true) ∧
    ((3≤y ∧ ¬adequate «rabbi-shimon-b-lakish» y e) ↔ 3≤y ∧ y<e+2) := by
  refine ⟨by decide, ?_⟩
  unfold adequate at *
  grind

theorem cross (y e : Nat) (x : adequate «rabbi-shimon-b-lakish» y e) (n : Nat) : (participant «rabbi-abahu» = true ∧
     participant «rabbi-yose-b-chanina» = true ∧
     participant «levi-b-sisi» = true ∧
     participant «the-house-of-rebbi-yanna» = true) ∧
    (¬adequate «rabbi-shimon-b-lakish» y (e+n) ↔ y-e-2<n) := by
  refine ⟨by decide, ?_⟩
  unfold adequate at *
  grind

end Talmud.WinnowingExpense
