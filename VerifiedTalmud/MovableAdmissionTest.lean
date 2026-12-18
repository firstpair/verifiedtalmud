import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 29b:17. Rav Ashi distinguishes extant movables from land because collection is still required.
MODEL: Compare a test accepting present availability with a stricter reading requiring no remaining collection. Model only the proposed land analogy.
-/
namespace Talmud.MovableAdmissionTest
open Catalog

def test (v : Person) (a c : Prop) := v=«rav-ashi» ∧ (a ∧ ¬c)

def attribution17 : List String := ["רבינא", "איקלע", "לדמהריא", "א\"ל", "רב", "דימי", "בר", "רב", "הונא", "מדמהריא", "לרבינא", "מטלטלי", "ואיתנהו", "בעינייהו", "מאי", "אמר", "ליה", "כמקרקעי", "דמו", "רב", "אשי", "אמר", "כיון", "דמחסרי", "גוביינא", "לא"]

def participant (p : Person) : Bool :=
  if p = «ravina-unspecified» then decide ((attribution17.drop 0).take 1 = ["רבינא"]) else
  if p = «rav-dimi-son-of-rav-huna-of-dimhorya» then decide ((attribution17.drop 4).take 6 = ["רב", "דימי", "בר", "רב", "הונא", "מדמהריא"]) else
  false

theorem criterion (a c : Prop) :
    (participant «ravina-unspecified» = true ∧
     participant «rav-dimi-son-of-rav-huna-of-dimhorya» = true) ∧
    (a ∧ ¬test «rav-ashi» a c ↔ a ∧ c) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (a c : Prop) :
    (participant «ravina-unspecified» = true ∧
     participant «rav-dimi-son-of-rav-huna-of-dimhorya» = true) ∧
    ((test «rav-ashi» a c ↔ test «rav-ashi» a (¬c)) ↔ ¬a) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.MovableAdmissionTest
