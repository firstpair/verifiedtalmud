import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 85b:6-8. Rabbi Yoḥanan accepts the named claimant. The continuation considers the honorific and the testator’s familiarity.
MODEL: Test only the name filter for an otherwise unopposed Toviya, keeping competing priorities separate.
-/
namespace Talmud.ToviyaClaim
open Catalog

def test (v : Person) (titled familiar : Prop) := v=«rabbi-yochanan-b-napacha» ∧ (¬titled ∨ familiar)

def attribution6 : List String := ["ההוא", "דאמר", "להו", "נכסיי", "לטוביה", "שכיב", "אתא", "טוביה", "א\"ר", "יוחנן", "הרי", "בא", "טוביה"]
def attribution7 : List String := ["אמר", "טוביה", "ואתא", "רב", "טוביה", "לטוביה", "אמר", "לרב", "טוביה", "לא", "אמר", "ואי", "איניש", "דגיס", "ביה", "הא", "גיס", "ביה", "אתו", "שני", "טוביה", "שכן", "ותלמיד", "חכם", "תלמיד", "חכם", "קודם", "קרוב", "ות\"ח", "ת\"ח", "קודם"]

def participant (p : Person) : Bool :=
  if p = «toviya-ketubot-85b» then decide ((attribution6.drop 6).take 2 = ["אתא", "טוביה"]) else
  if p = «rav-toviya-ketubot-85b» then decide ((attribution7.drop 2).take 3 = ["ואתא", "רב", "טוביה"]) else
  false

theorem sensitivity (t : Prop) :
    (participant «toviya-ketubot-85b» = true ∧
     participant «rav-toviya-ketubot-85b» = true) ∧
    ((test «rabbi-yochanan-b-napacha» t True ↔ test «rabbi-yochanan-b-napacha» t False) ↔ ¬t) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem ambiguity (f : Prop) :
    (participant «toviya-ketubot-85b» = true ∧
     participant «rav-toviya-ketubot-85b» = true) ∧
    (test «rabbi-yochanan-b-napacha» False f ∧ test «rabbi-yochanan-b-napacha» True f ↔ f) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.ToviyaClaim
