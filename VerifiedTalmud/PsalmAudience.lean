import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! Pesachim 117a:11. DISPUTE: whom David addresses. MODEL:
two classes of wording, three readings. Restrict to the singular and
plural examples in this passage. -/
namespace Talmud.PsalmAudience
open Catalog

def personal (teacher subject : Person) (singular : Bool) :=
  subject = «king-david» ∧ (teacher = «rabbi-eliezer-b-hyrcanus» ∨ (teacher ≠ «rabbi-yehoshua-b-hananyah» ∧ singular = true))

def explained (teacher : Person) (singular individual : Bool) :=
  ((teacher = «rabbi-eliezer-b-hyrcanus» ∨ teacher = «rabbi-yehoshua-b-hananyah») ∧ (individual = true ↔ personal teacher «king-david» singular))

def attribution11 : List String := ["ת\"ר", "כל", "שירות", "ותושבחות", "שאמר", "דוד", "בספר", "תהלים", "ר\"א", "אומר", "כנגד", "עצמו", "אמרן", "רבי", "יהושע", "אומר", "כנגד", "ציבור", "אמרן", "וחכ\"א", "יש", "מהן", "כנגד", "ציבור", "ויש", "מהן", "כנגד", "עצמו", "האמורות", "בלשון", "יחיד", "כנגד", "עצמו", "האמורות", "בלשון", "רבים", "כנגד", "ציבור"]

def participant (p : Person) : Bool :=
  if p = «king-david» then decide ((attribution11.drop 5).take 1 = ["דוד"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((attribution11.drop 8).take 1 = ["ר\"א"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((attribution11.drop 13).take 2 = ["רבי", "יהושע"]) else
  false

theorem self (s b : Bool) : (participant «rabbi-eliezer-b-hyrcanus» = true ∧
     participant «king-david» = true) ∧
    (explained «rabbi-eliezer-b-hyrcanus» s b ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  simp [explained,personal]

theorem publicReading (s b : Bool) : (participant «rabbi-yehoshua-b-hananyah» = true ∧
     participant «king-david» = true) ∧
    (explained «rabbi-yehoshua-b-hananyah» s b ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  have n : «rabbi-yehoshua-b-hananyah» ≠ «rabbi-eliezer-b-hyrcanus» := by decide
  cases b <;> simp [explained,personal,n]

theorem split (s : Bool) :
    (participant «rabbi-eliezer-b-hyrcanus» = true ∧
     participant «rabbi-yehoshua-b-hananyah» = true ∧
     participant «king-david» = true) ∧
    ((explained «rabbi-eliezer-b-hyrcanus» s s ↔ s = true) ∧ (explained «rabbi-yehoshua-b-hananyah» s s ↔ s = false)) := by
  refine ⟨by decide, ?_⟩
  exact ⟨(self _ _).2,(publicReading _ _).2⟩

theorem noConstant (p : Person) : (participant «rabbi-eliezer-b-hyrcanus» = true ∧
     participant «rabbi-yehoshua-b-hananyah» = true ∧
     participant «king-david» = true) ∧
    (¬∀ s, explained p s s) := by
  refine ⟨by decide, ?_⟩
  intro h
  rcases (h true).1 with rfl|rfl
  · exact (by decide : false ≠ true) ((self _ _).2.mp (h false))
  · exact (by decide : true ≠ false) ((publicReading _ _).2.mp (h true))

end Talmud.PsalmAudience
