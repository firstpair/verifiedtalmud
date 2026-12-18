import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 103b:9-12. Rav’s inference from Levi’s arrival is defended by two alternative arguments about Rabbi Afes and Rabbi Hanina bar Hama.
MODEL: Condition on the arrival and the two proposed successions. Let Afes dying first be the reported branch and Hanina dying first the alternative. Either Levi’s deference or certainty of the designation excludes the alternative.
-/
namespace Talmud.AcademySuccessionEvidence
open Catalog

def test (v w : Person) (a h d p : Prop) := v=«rabbi-aphes» ∧ w=«rabbi-chanina-b-chama» ∧ ((a ∨ h) ∧ ¬(a ∧ h) ∧ (h → ¬d ∧ ¬p))

def attribution9 : List String := ["חנינא", "בר", "חמא", "ישב", "בראש", "לא", "קיבל", "רבי", "חנינא", "שהיה", "ר'", "אפס", "גדול", "ממנו", "שתי", "שנים", "ומחצה", "יתיב", "רבי", "אפס", "ברישא", "ויתיב", "רבי", "חנינא", "אבראי", "ואתא", "לוי", "ויתיב", "גביה"]
def attribution10 : List String := ["נח", "נפשיה", "דרבי", "אפס", "ויתיב", "רבי", "חנינא", "ברישא", "ולא", "הוה", "ליה", "ללוי", "איניש", "למיתב", "גביה", "וקאתא", "לבבל", "והיינו", "דאמרי", "ליה", "לרב", "גברא", "רבה", "אקלע", "לנהרדעא", "ומטלע", "ודריש", "כלילא", "שרי", "אמר", "שמע", "מינה", "נח", "נפשיה", "דרבי", "אפס", "ויתיב", "רבי", "חנינא", "ברישא", "ולא", "הוה", "ליה", "ללוי", "איניש", "למיתב", "גביה", "וקאתא"]
def attribution12 : List String := ["ואי", "בעית", "אימא", "כיון", "דאמר", "ר'", "חנינא", "בר", "חמא", "ישב", "בראש", "לא", "סגי", "דלא", "מליך", "דכתיב", "בהו", "בצדיקים", "(איוב", "כב,", "כח)", "ותגזר", "אומר", "ויקם", "לך"]

def participant (p : Person) : Bool :=
  if p = «levi-b-sisi» then decide ((attribution9.drop 26).take 1 = ["לוי"]) else
  if p = «rav» then decide ((attribution10.drop 20).take 1 = ["לרב"]) else
  if p = «rabi» then decide ((attribution12.drop 4).take 3 = ["דאמר", "ר'", "חנינא"]) else
  false

theorem criterion (a h d p : Prop) (q : test «rabbi-aphes» «rabbi-chanina-b-chama» a h d p) (k : d ∨ p) :
    (participant «levi-b-sisi» = true ∧
     participant «rav» = true ∧
     participant «rabi» = true) ∧
    (a ∧ ¬h) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-aphes»,«rabbi-chanina-b-chama»] at * <;> grind

theorem boundary (d p : Prop) :
    (participant «levi-b-sisi» = true ∧
     participant «rav» = true ∧
     participant «rabi» = true) ∧
    (test «rabbi-aphes» «rabbi-chanina-b-chama» True False d p ∧ test «rabbi-aphes» «rabbi-chanina-b-chama» False True d p ↔ ¬d ∧ ¬p) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-aphes»,«rabbi-chanina-b-chama»] at * <;> grind

end Talmud.AcademySuccessionEvidence
