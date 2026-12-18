import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.HallelOccasion
open Catalog
set_option autoImplicit false

def occasion (p : Person) (s j : Prop) := (p=«rabbi-eliezer-b-hyrcanus» ∧ s) ∨ (p=«rabbi-yehudah-b-ilai» ∧ j)

def attribution18 : List String := ["ת\"ר", "הלל", "זה", "מי", "אמרו", "ר\"א", "אומר", "משה", "וישראל", "אמרוהו", "בשעה", "שעמדו", "על", "הים", "הם", "אמרו", "(תהלים", "קטו,", "א)", "לא", "לנו", "ה'", "לא", "לנו", "משיבה", "רוח", "הקודש", "ואמרה", "להן", "(ישעיהו", "מח,", "יא)", "למעני", "למעני", "אעשה", "רבי", "יהודה", "אומר", "יהושע", "וישראל", "אמרוהו", "בשעה", "שעמדו", "עליהן", "מלכי", "כנען", "הם", "אמרו", "לא", "לנו", "ומשיבה", "וכו'"]

def participant (p : Person) : Bool :=
  if p = «moses» then decide ((attribution18.drop 7).take 1 = ["משה"]) else
  if p = «joshua» then decide ((attribution18.drop 38).take 1 = ["יהושע"]) else
  if p = «isaiah» then decide ((attribution18.drop 29).take 3 = ["(ישעיהו", "מח,", "יא)"]) else
  false

theorem first (s j : Prop) (x : ¬(s ∧ j)) (h : occasion «rabbi-eliezer-b-hyrcanus» s j) : (participant «moses» = true ∧
     participant «joshua» = true ∧
     participant «isaiah» = true) ∧
    (¬occasion «rabbi-yehudah-b-ilai» s j) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold occasion at *
  grind

theorem repeatable (s j : Prop) : (participant «moses» = true ∧
     participant «joshua» = true ∧
     participant «isaiah» = true) ∧
    ((occasion «rabbi-eliezer-b-hyrcanus» s j ∧ occasion «rabbi-yehudah-b-ilai» s j) ↔ s ∧ j) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold occasion at *
  grind

end Talmud.HallelOccasion
