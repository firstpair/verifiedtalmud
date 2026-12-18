import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.PatronymicReading
open Catalog

/- SOURCE: Megillah 25b:10–14.
MODELING: Limit to the body of Reuben’s incident and the two Amnon formulations here. The final clause exception in the Kavul episode lies outside this model. Persons identify narrative subjects. -/

def read (p : Person) (father : Option Person) :=
  p = «reuben» ∨ (p = «amnon» ∧ father = none)
def render (p : Person) (father : Option Person) :=
  p = «amnon» ∧ father = none

def attribution10 : List String := ["ואלו", "נקרין", "ולא", "מתרגמין", "(רעבד\"ן", "סימן)", "מעשה", "ראובן", "נקרא", "ולא", "מתרגם", "ומעשה", "ברבי", "חנינא", "בן", "גמליאל", "שהלך", "לכבול", "והיה", "קורא", "חזן", "הכנסת", "(בראשית", "לה,", "כב)", "ויהי", "בשכון", "ישראל", "ואמר", "לו", "למתורגמן", "(הפסק)", "אל", "תתרגם", "אלא", "אחרון", "ושיבחוהו", "חכמים"]
def attribution12 : List String := ["תניא", "ר\"ש", "בן", "אלעזר", "אומר", "לעולם", "יהא", "אדם", "זהיר", "בתשובותיו", "שמתוך", "תשובה", "שהשיבו", "אהרן", "למשה", "פקרו", "המערערים", "שנאמר", "(שמות", "לב,", "כד)", "ואשליכהו", "באש", "ויצא", "העגל", "הזה:"]

def participant (p : Person) : Bool :=
  if p = «rabbi-hanina-b-gamliel» then decide ((attribution10.drop 12).take 4 = ["ברבי", "חנינא", "בן", "גמליאל"]) else
  if p = «rabbi-shimon-b-elazar» then decide ((attribution12.drop 1).take 3 = ["ר\"ש", "בן", "אלעזר"]) else
  if p = «aaron» then decide ((attribution12.drop 13).take 1 = ["אהרן"]) else
  if p = «moses» then decide ((attribution12.drop 14).take 1 = ["למשה"]) else
  false

theorem sameName :
    (participant «rabbi-hanina-b-gamliel» = true ∧
     participant «rabbi-shimon-b-elazar» = true ∧
     participant «aaron» = true ∧
     participant «moses» = true) ∧
    (¬∃ verdict : Person → Prop, ∀ f, verdict «amnon» ↔ read «amnon» f) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨v,h⟩
  have a := h none
  have b := h (some «king-david»)
  have ne : «amnon» ≠ «reuben» := by decide
  unfold read at *
  grind

theorem asymmetric (p : Person) (f : Option Person) :
    (participant «rabbi-hanina-b-gamliel» = true ∧
     participant «rabbi-shimon-b-elazar» = true ∧
     participant «aaron» = true ∧
     participant «moses» = true) ∧
    ((read p f ∧ ¬render p f) ↔ p = «reuben») := by
  refine ⟨by decide, ?_⟩
  have ne : «amnon» ≠ «reuben» := by decide
  unfold read render
  grind

end Talmud.PatronymicReading
