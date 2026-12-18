import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Taanit 8b:11. Rabbah bar Sheila compares a rainy day to judgment and Amemar gives the need for rain as a counterweight.
MODEL: Model the argument for praying for cancellation as requiring both hardship and lack of public need. This formalizes the stated counterfactual, not a weather prescription.
-/
namespace Talmud.RainCancellationCounterfactual
open Catalog

def test (v w : Person) (h n : Prop) := v=«rabba-bar-sheila» ∧ w=«amemar» ∧ (h ∧ ¬n)

def attribution11 : List String := ["אמר", "רבי", "יצחק", "אפילו", "שנים", "כשני", "אליהו", "וירדו", "גשמים", "בערבי", "שבתות", "אינן", "אלא", "סימן", "קללה", "היינו", "דאמר", "רבה", "בר", "שילא", "קשה", "יומא", "דמיטרא", "כיומא", "דדינא", "אמר", "אמימר", "אי", "לא", "דצריך", "לברייתא", "בעינן", "רחמי", "ומבטלינן", "ליה"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((attribution11.drop 1).take 2 = ["רבי", "יצחק"]) else
  if p = «elijah» then decide ((attribution11.drop 6).take 1 = ["אליהו"]) else
  false

theorem criterion (h n : Prop) :
    (participant «rabbi-yitzhak» = true ∧
     participant «elijah» = true) ∧
    (test «rabba-bar-sheila» «amemar» h n ∨ test «rabba-bar-sheila» «amemar» h (¬n) ↔ h) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabba-bar-sheila»,«amemar»] at * <;> grind

theorem boundary (h n a b : Prop) (q : test «rabba-bar-sheila» «amemar» h n) :
    (participant «rabbi-yitzhak» = true ∧
     participant «elijah» = true) ∧
    (test «rabba-bar-sheila» «amemar» (h ∨ a) (n ∨ b) ↔ ¬b) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabba-bar-sheila»,«amemar»] at * <;> grind

end Talmud.RainCancellationCounterfactual
