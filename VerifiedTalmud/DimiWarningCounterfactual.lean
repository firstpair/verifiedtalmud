import VerifiedTalmud.Catalog
/-! 34b:9. Hold the underlying monetary obligation fixed. Compare requiring actual warning with applying the exemption that would follow a warning. In the position attributed to Resh Lakish, the exemption is unchanged when only actual warning is varied. -/
namespace Talmud.DimiWarningCounterfactual
open Catalog

def words : List String := ["ואזדו", "לטעמייהו", "דכי", "אתא", "רב", "דימי", "אמר", "חייבי", "מיתות", "שוגגין", "וחייבי", "מלקיות", "שוגגין", "ודבר", "אחר", "ר'", "יוחנן", "אמר", "חייב", "וריש", "לקיש", "אמר", "פטור", "ר'", "יוחנן", "אמר", "חייב", "דהא", "לא", "אתרו", "ביה", "ר\"ל", "אמר", "פטור", "כיון", "דאילו", "אתרו", "ביה", "פטור", "כי", "לא", "אתרו", "ביה", "נמי", "פטור"]

def exempt (p : Person) (warned wouldExempt : Bool) := wouldExempt && (warned || decide (p = «rabbi-shimon-b-lakish»))

def inPassage (p : Person) : Bool :=
  if p = «rav-dimi» then decide ((words.drop 5).take 1 = ["דימי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 16).take 1 = ["יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 20).take 1 = ["לקיש"]) else
  false

theorem textualCase (w e : Bool) :
    (inPassage «rav-dimi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 2).take 5 = ["דכי", "אתא", "רב", "דימי", "אמר"] ∧
     (words.drop 16).take 7 = ["יוחנן", "אמר", "חייב", "וריש", "לקיש", "אמר", "פטור"]) ∧
    (exempt «rabbi-yochanan-b-napacha» w e ≠ exempt «rabbi-shimon-b-lakish» w e ↔ w = false ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases e <;> decide

theorem consequence (e : Bool) :
    (inPassage «rav-dimi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 34).take 11 = ["כיון", "דאילו", "אתרו", "ביה", "פטור", "כי", "לא", "אתרו", "ביה", "נמי", "פטור"]) ∧
    (exempt «rabbi-shimon-b-lakish» true e = exempt «rabbi-shimon-b-lakish» false e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.DimiWarningCounterfactual
