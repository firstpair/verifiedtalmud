import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! Sotah 13a:7–11. SOURCE: Rebecca's two sons die on different days,
but are buried on one day. MODEL: natural-number dates with nonnegative
delays. No duration or historical date is assumed. -/
namespace Talmud.BurialDay
open Catalog

def sons (mother p : Person) := mother = «rebecca» ∧ (p = «jacob» ∨ p = «esau»)
def reading (d b : Person → Nat) := d «jacob» ≠ d «esau» ∧ b «jacob» = b «esau»

def attribution7 : List String := ["(מאילו", "מאילו)", "כיון", "שהגיעו", "למערת", "המכפלה", "אתא", "עשו", "קא", "מעכב", "אמר", "להן", "(בראשית", "לה,", "כז)", "ממרא", "קרית", "הארבע", "היא", "חברון", "ואמר", "רבי", "יצחק", "קרית", "ארבע", "ארבע", "זוגות", "היו", "אדם", "וחוה", "אברהם", "ושרה", "יצחק", "ורבקה", "יעקב", "ולאה", "איהו", "קברה", "ללאה", "בדידיה", "והאי", "דפייש", "דידי", "הוא"]
def attribution9 : List String := ["אמר", "להו", "הבו", "לי", "איגרתא", "אמרו", "ליה", "איגרתא", "בארעא", "דמצרים", "היא", "ומאן", "ניזיל", "ניזיל", "נפתלי", "דקליל", "כי", "איילתא", "דכתיב", "(בראשית", "מט,", "כא)", "נפתלי", "אילה", "שלוחה", "הנותן", "אמרי", "שפר", "א\"ר", "אבהו", "אל", "תקרי", "אמרי", "שפר", "אלא", "אמרי", "ספר"]
def attribution10 : List String := ["חושים", "בריה", "דדן", "תמן", "הוה", "ויקירן", "ליה", "אודניה", "אמר", "להו", "מאי", "האי", "ואמרו", "ליה", "קא", "מעכב", "האי", "עד", "דאתי", "נפתלי", "מארעא", "דמצרים", "אמר", "להו", "ועד", "דאתי", "נפתלי", "מארעא", "דמצרים", "יהא", "אבי", "אבא", "מוטל", "בבזיון", "שקל", "קולפא", "מחייה", "ארישיה", "נתרן", "עיניה", "ונפלו", "אכרעא", "דיעקב", "פתחינהו", "יעקב", "לעיניה", "ואחיך", "והיינו", "דכתיב", "(תהלים", "נח,", "יא)", "ישמח", "צדיק", "כי", "חזה", "נקם", "פעמיו", "ירחץ", "בדם", "הרשע"]
def attribution11 : List String := ["באותה", "שעה", "נתקיימה", "נבואתה", "של", "רבקה", "דכתיב", "(בראשית", "כז,", "מה)", "למה", "אשכל", "גם", "שניכם", "יום", "אחד", "ואע\"ג", "דמיתתן", "לא", "ביום", "אחד", "הואי", "קבורתן", "מיהא", "ביום", "אחד", "הואי"]

def participant (p : Person) : Bool :=
  if p = «jacob» then decide ((attribution7.drop 34).take 1 = ["יעקב"]) else
  if p = «esau» then decide ((attribution7.drop 7).take 1 = ["עשו"]) else
  if p = «naftali» then decide ((attribution9.drop 13).take 2 = ["ניזיל", "נפתלי"]) else
  if p = «rabbi-abahu» then decide ((attribution9.drop 29).take 1 = ["אבהו"]) else
  if p = «hushim» then decide ((attribution10.drop 0).take 1 = ["חושים"]) else
  if p = «dan» then decide ((attribution10.drop 2).take 1 = ["דדן"]) else
  if p = «rebecca» then decide ((attribution11.drop 5).take 1 = ["רבקה"]) else
  false

theorem common (d b : Person → Nat) (h : reading d b) (p q : Person)
    (hp : sons «rebecca» p) (hq : sons «rebecca» q) : (participant «jacob» = true ∧
     participant «esau» = true ∧
     participant «naftali» = true ∧
     participant «rabbi-abahu» = true ∧
     participant «hushim» = true ∧
     participant «dan» = true ∧
     participant «rebecca» = true) ∧
    (b p = b q) := by
  refine ⟨by decide, ?_⟩
  rcases hp.2 with rfl|rfl <;> rcases hq.2 with rfl|rfl
  · rfl
  · exact h.2
  · exact h.2.symm
  · rfl

theorem unequalWait (d w : Person → Nat) (h : reading d (fun p => d p + w p)) :
    (participant «rebecca» = true) ∧
    (w «jacob» ≠ w «esau») := by
  refine ⟨by decide, ?_⟩
  obtain ⟨a,b⟩ := h
  dsimp only at b
  omega

theorem order (d w : Person → Nat) (h : reading d (fun p => d p + w p)) :
    (participant «rebecca» = true) ∧
    (d «jacob» < d «esau» ↔ w «esau» < w «jacob») := by
  refine ⟨by decide, ?_⟩
  have a := h.2
  dsimp only at a
  omega

theorem exampleDays : (participant «rebecca» = true ∧
     sons «rebecca» «jacob» ∧
     sons «rebecca» «esau») ∧
    (∃ d b : Person → Nat, reading d b ∧ (∀ p, d p ≤ b p)) := by
  refine ⟨by unfold sons; decide, ?_⟩
  refine ⟨fun p => if p = «jacob» then 0 else 1, fun _ => 1, ?_, ?_⟩
  · unfold reading
    decide
  · intro p
    dsimp only
    split <;> decide

end Talmud.BurialDay
