import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 50a:13-15. Rava answers that a partners’ offering shares the relevant treatment with a public offering. The court-error bull nevertheless distinguishes the categories.
MODEL: Compare the proposed legal explanations for the priestly group. Test exemption from the disputed disposal and inclusion in the court-error rule separately.
-/
namespace Talmud.PriestlyPartnersCategory
open Catalog

def test (v : Person) (publicGroup partners courtError : Prop) := v=«rava» ∧ (publicGroup ∨ partners ∧ ¬courtError)

def attribution13 : List String := ["והתניא", "פר", "של", "יוה\"כ", "ושעיר", "של", "יום", "הכפורים", "שאבדו", "והפריש", "אחרים", "תחתיהן", "כולם", "ימותו", "דברי", "רבי", "יהודה", "רבי", "(אליעזר)", "ורבי", "שמעון", "אומרים", "ירעו", "עד", "שיסתאבו", "וימכרו", "ויפלו", "דמיהן", "לנדבה", "שאין", "חטאת", "צבור", "מתה"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((attribution13.drop 15).take 2 = ["רבי", "יהודה"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((attribution13.drop 17).take 2 = ["רבי", "(אליעזר)"]) else
  if p = «rabbi-elazar-b-shamua» then decide ((attribution13.drop 18).take 3 = ["(אליעזר)", "ורבי", "שמעון"]) else
  if p = «shimon-bar-yochai» then decide ((attribution13.drop 19).take 2 = ["ורבי", "שמעון"]) else
  if p = «abaye» then decide ((attribution13.drop 0).take 1 = ["והתניא"]) else
  false

theorem criterion (g p : Prop) :
    (participant «rabbi-yehudah-b-ilai» = true ∧
     participant «rabbi-eliezer-b-hyrcanus» = true ∧
     participant «rabbi-elazar-b-shamua» = true ∧
     participant «shimon-bar-yochai» = true ∧
     participant «abaye» = true) ∧
    (test «rava» g p False ∧ ¬test «rava» g p True ↔ ¬g ∧ p) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (g p : Prop) :
    (participant «rabbi-yehudah-b-ilai» = true ∧
     participant «rabbi-eliezer-b-hyrcanus» = true ∧
     participant «rabbi-elazar-b-shamua» = true ∧
     participant «shimon-bar-yochai» = true ∧
     participant «abaye» = true) ∧
    ((∀ c : Prop, test «rava» g p c) ↔ g) := by
  refine ⟨by decide, ?_⟩
  constructor
  · intro h
    simpa [test] using h True
  · intro h c
    simp [test,h]

end Talmud.PriestlyPartnersCategory
