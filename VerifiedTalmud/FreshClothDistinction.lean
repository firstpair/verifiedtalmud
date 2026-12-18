import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.FreshClothDistinction
open Catalog
set_option autoImplicit false

def classification (p : Person) (c r v : Prop) := p=«rava» ∧ (c ∧ (v ↔ ¬r))

def attribution6 : List String := ["ובשעה", "שהיא", "עוברת", "וכו'", "אמר", "ר'", "אמי", "אמר", "רבי", "ינאי", "וזהו", "עדן", "של", "צנועות", "א\"ל", "רבי", "אבא", "בר", "ממל", "לר'", "אמי", "תנא", "תני", "צריכות", "ואת", "תני", "צנועות", "אמר", "ליה", "שאני", "אומר", "כל", "המקיים", "דברי", "חכמים", "נקרא", "צנוע"]

def participant (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((attribution6.drop 5).take 2 = ["ר'", "אמי"]) else
  if p = «rabbi-yannai» then decide ((attribution6.drop 8).take 2 = ["רבי", "ינאי"]) else
  if p = «rebbi-abba-b-rebbi-mamal» then decide ((attribution6.drop 15).take 4 = ["רבי", "אבא", "בר", "ממל"]) else
  false

theorem contrast (c r v : Prop) (h : classification «rava» c r v) : (participant «rabbi-ammi» = true ∧
     participant «rabbi-yannai» = true ∧
     participant «rebbi-abba-b-rebbi-mamal» = true) ∧
    ((c ∧ ¬v ↔ r)) := by
  refine ⟨by decide, ?_⟩
  unfold classification at *
  grind

theorem change (c r v a u : Prop) (h : classification «rava» c r v) (k : classification «rava» c a u) : (participant «rabbi-ammi» = true ∧
     participant «rabbi-yannai» = true ∧
     participant «rebbi-abba-b-rebbi-mamal» = true) ∧
    ((v≠u ↔ r≠a)) := by
  refine ⟨by decide, ?_⟩
  unfold classification at *
  grind

end Talmud.FreshClothDistinction
