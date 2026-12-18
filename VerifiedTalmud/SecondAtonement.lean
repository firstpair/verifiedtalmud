import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SecondAtonement
open Catalog
set_option autoImplicit false

def purpose (p : Person) (a f : Prop) := p=«rav-ashi» ∧ f → ¬a

def attribution9 : List String := ["אמר", "רב", "ששת", "בריה", "דרב", "אידי", "מסתברא", "דלא", "כיפרו", "דאי", "סלקא", "דעתך", "כיפרו", "שני", "למה", "הוא", "בא"]
def attribution11 : List String := ["אמר", "רב", "אשי", "רב", "שישא", "בריה", "דרב", "אידי", "הכי", "קא", "קשיא", "ליה", "אי", "אמרת", "בשלמא", "לא", "כיפרו", "שלא", "לשמו", "מכח", "לשמו", "קאתי", "ושני", "למה", "הוא", "בא", "לכפר", "אלא", "אי", "אמרת", "כיפרו", "שני", "למה", "הוא", "בא:"]

def participant (p : Person) : Bool :=
  if p = «rav-sheshet-b-rav-idi» then decide ((attribution9.drop 0).take 6 = ["אמר", "רב", "ששת", "בריה", "דרב", "אידי"]) else
  if p = «rav-shesha-b-rav-idi» then decide ((attribution11.drop 3).take 5 = ["רב", "שישא", "בריה", "דרב", "אידי"]) else
  false

theorem infer (a f : Prop) (h : purpose «rav-ashi» a f) (x : f) : (participant «rav-sheshet-b-rav-idi» = true ∧
     participant «rav-shesha-b-rav-idi» = true) ∧
    (¬a ∧ ¬purpose «rav-ashi» True f) := by
  refine ⟨by decide, ?_⟩
  unfold purpose at *
  grind

theorem escape (a : Prop) : (participant «rav-sheshet-b-rav-idi» = true ∧
     participant «rav-shesha-b-rav-idi» = true) ∧
    (purpose «rav-ashi» a False ∧ ¬purpose «rav-ashi» a True ↔ a) := by
  refine ⟨by decide, ?_⟩
  unfold purpose at *
  grind

end Talmud.SecondAtonement
