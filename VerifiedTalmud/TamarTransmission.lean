import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.TamarTransmission
open Catalog

/- SOURCE: Sotah 10b:6.
MODELING: Keep the three alternative transmissions of the lesson drawn from Tamar separate. The first intermediary is Rav Zutra bar Tuviyya. The second authority’s title Hasida is rendered the Pious. -/

def route (subject : Person) (via : Person) (origin : Person) :=
  subject=«tamar» ∧ ((via=«rav-zutra-b-tuviah» ∧ origin=rav) ∨
  (via=«rabbi-chana-b-bizna» ∧ origin=«rabbi-shimon-hasida») ∨
  (via=«rabbi-yochanan-b-napacha» ∧ origin=«shimon-bar-yochai»))

def attribution6 : List String := ["(בראשית", "לח,", "כה)", "והיא", "שלחה", "אל", "חמיה", "לאמר", "לאיש", "אשר", "אלה", "לו", "אנכי", "הרה", "ותימא", "ליה", "מימר", "אמר", "רב", "זוטרא", "בר", "טוביה", "אמר", "רב", "ואמרי", "לה", "אמר", "רב", "חנא", "בר", "ביזנא", "אמר", "רבי", "שמעון", "חסידא", "ואמרי", "לה", "אמר", "רבי", "יוחנן", "משום", "ר'", "שמעון", "בן", "יוחי", "נוח", "לו", "לאדם", "שיפיל", "עצמו", "לתוך", "כבשן", "האש", "ואל", "ילבין", "פני", "חבירו", "ברבים", "מנלן", "מתמר"]

def participant (p : Person) : Bool :=
  if p = «rav-zutra-b-tuviah» then decide ((attribution6.drop 18).take 4 = ["רב", "זוטרא", "בר", "טוביה"]) else
  if p = «rav» then decide ((attribution6.drop 22).take 3 = ["אמר", "רב", "ואמרי"]) else
  if p = «rabbi-chana-b-bizna» then decide ((attribution6.drop 27).take 4 = ["רב", "חנא", "בר", "ביזנא"]) else
  if p = «rabbi-shimon-hasida» then decide ((attribution6.drop 32).take 3 = ["רבי", "שמעון", "חסידא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution6.drop 38).take 2 = ["רבי", "יוחנן"]) else
  if p = «shimon-bar-yochai» then decide ((attribution6.drop 42).take 3 = ["שמעון", "בן", "יוחי"]) else
  false

theorem unique (v : Person) (a b : Person) (x : route «tamar» v a) (y : route «tamar» v b) :
    (participant «rav-zutra-b-tuviah» = true ∧
     participant «rav» = true ∧
     participant «rabbi-chana-b-bizna» = true ∧
     participant «rabbi-shimon-hasida» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «shimon-bar-yochai» = true) ∧
    (a=b) := by
  refine ⟨by decide, ?_⟩
  have h : «rabbi-chana-b-bizna» ≠ «rabbi-yochanan-b-napacha» := by decide
  have z₁ : «rav-zutra-b-tuviah» ≠ «rabbi-chana-b-bizna» := by decide
  have z₂ : «rav-zutra-b-tuviah» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold route at *
  grind

theorem identifies (v : Person) (s : Person) (h : route «tamar» v s) :
    (participant «rav-zutra-b-tuviah» = true ∧
     participant «rav» = true ∧
     participant «rabbi-chana-b-bizna» = true ∧
     participant «rabbi-shimon-hasida» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «shimon-bar-yochai» = true) ∧
    ((v=«rabbi-chana-b-bizna» ↔ s=«rabbi-shimon-hasida»)) := by
  refine ⟨by decide, ?_⟩
  have a : «rabbi-chana-b-bizna» ≠ «rabbi-yochanan-b-napacha» := by decide
  have b : rav ≠ «rabbi-shimon-hasida» := by decide
  have c : «shimon-bar-yochai» ≠ «rabbi-shimon-hasida» := by decide
  have z₁ : «rav-zutra-b-tuviah» ≠ «rabbi-chana-b-bizna» := by decide
  have z₂ : «rav-zutra-b-tuviah» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold route at h
  grind

theorem ambiguous :
    (participant «rav-zutra-b-tuviah» = true ∧
     participant «rav» = true ∧
     participant «rabbi-chana-b-bizna» = true ∧
     participant «rabbi-shimon-hasida» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «shimon-bar-yochai» = true) ∧
    (¬∃ a, ∀ v s, route «tamar» v s → s=a) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨a,h⟩
  have x := h «rav-zutra-b-tuviah» rav (by simp [route])
  have y := h «rabbi-chana-b-bizna» «rabbi-shimon-hasida» (by simp [route])
  exact (show rav ≠ «rabbi-shimon-hasida» by decide) (x.trans y.symm)

end Talmud.TamarTransmission
