import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 103b:5–8. Model only the proposed obstacle to the firstborn’s appointment. The two dimensions of succession are independent. The passage does not evaluate Shimon’s fear of sin. -/
namespace Talmud.SuccessionTest
open Catalog

def answer (son : Person) (wisdom fear : Prop) :=
  son = «rabban-gamliel-b-rabbi-(iii)» ∧ ¬ wisdom ∧ fear
def directive (sage president : Person) := sage = «rabbi-shimon-b-rabbi» ∧ president = «rabban-gamliel-b-rabbi-(iii)»
def attribution5 : List String := ["שמעון", "בני", "חכם:", "מאי", "קאמר", "הכי", "קאמר", "אע\"פ", "ששמעון", "בני", "חכם", "גמליאל", "בני", "נשיא"]
def attribution6 : List String := ["אמר", "לוי", "צריכא", "למימר", "אמר", "רבי", "שמעון", "בר", "רבי", "צריכא", "לך", "ולמטלעתך", "מאי", "קשיא", "ליה", "הא", "קרא", "קאמר", "(דברי", "הימים", "ב", "כא,", "ג)", "ואת", "הממלכה", "נתן", "ליהורם", "כי", "הוא", "הבכור"]
def attribution8 : List String := ["ורבי", "מאי", "טעמא", "עבד", "הכי", "נהי", "דאינו", "ממלא", "מקום", "אבותיו", "בחכמה", "ביראת", "חטא", "ממלא", "מקום", "אבותיו", "הוה:"]

def participant (p : Person) : Bool :=
  if p = «rabban-gamliel-b-rabbi-(iii)» then decide ((attribution5.drop 11).take 2 = ["גמליאל", "בני"]) else
  if p = «levi-b-sisi» then decide ((attribution6.drop 1).take 1 = ["לוי"]) else
  if p = «rabbi-shimon-b-rabbi» then decide ((attribution6.drop 5).take 4 = ["רבי", "שמעון", "בר", "רבי"]) else
  if p = «yehoram-king-of-judah» then decide ((attribution6.drop 26).take 1 = ["ליהורם"]) else
  if p = «rabi» then decide ((attribution8.drop 0).take 1 = ["ורבי"]) else
  false

theorem compatible (s p : Person) (h : directive s p) : (participant «rabban-gamliel-b-rabbi-(iii)» = true ∧
     participant «levi-b-sisi» = true ∧
     participant «rabbi-shimon-b-rabbi» = true ∧
     participant «yehoram-king-of-judah» = true ∧
     participant «rabi» = true) ∧
    (answer p False True ∧ s ≠ p) := by
  refine ⟨by decide, ?_⟩
  rcases h with ⟨rfl,rfl⟩
  exact ⟨⟨rfl,id,trivial⟩, by decide⟩
theorem necessary (s p : Person) (h : directive s p) (w f : Prop) (a : answer p w f) :
    (participant «rabban-gamliel-b-rabbi-(iii)» = true ∧
     participant «levi-b-sisi» = true ∧
     participant «rabbi-shimon-b-rabbi» = true ∧
     participant «yehoram-king-of-judah» = true ∧
     participant «rabi» = true) ∧
    (¬answer s w f ∧ ¬(w ↔ f)) := by
  refine ⟨by decide, ?_⟩
  exact ⟨fun b => (compatible _ _ h).2.2 (b.1.trans a.1.symm),fun e => a.2.1 (e.mpr a.2.2)⟩

end Talmud.SuccessionTest
