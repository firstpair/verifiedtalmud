import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.IncidentalCooking
open Catalog
set_option autoImplicit false

/-! DISPUTE 38a:6–8. MODELING isolate the rejected cooking argument
and the eventual uncertainty about species. Hold other issues fixed. -/
def bar (foreign intended doubtful : Prop) := doubtful ∨ (foreign ∧ intended)
def caseOf (p : Person) (foreign intended doubtful : Prop) :=
  (p = «rav-berona» ∧ foreign ∧ ¬intended ∧ doubtful) ∨
  (p = «rabbi-yochanan-b-napacha» ∧ foreign ∧ ¬intended ∧ ¬doubtful)

def attribution6 : List String := ["אמר", "רב", "ברונא", "אמר", "רב", "עובד", "כוכבים", "שהצית", "את", "האור", "באגם", "כל", "החגבים", "שבאגם", "אסורין", "ה\"ד", "אילימא", "דלא", "ידע", "הי", "טהור", "והי", "טמא", "מאי", "איריא", "עובד", "כוכבים", "אפילו", "ישראל", "נמי", "אלא", "משום", "בישולי", "עובדי", "כוכבים"]
def attribution7 : List String := ["כי", "האי", "גוונא", "מי", "אסיר", "והאמר", "רב", "חנן", "בר", "אמי", "א\"ר", "פדת", "א\"ר", "יוחנן", "האי", "עובד", "כוכבים", "דחריך", "רישא", "שרי", "למיכל", "מיניה", "אפילו", "מריש", "אוניה", "אלמא", "לעבורי", "שער", "קמיכוין", "ה\"נ", "לגלויי", "אגמא", "קא", "מיכוין"]

def participant (p : Person) : Bool :=
  if p = «rav-berona» then decide ((attribution6.drop 1).take 2 = ["רב", "ברונא"]) else
  if p = «rav» then decide ((attribution6.drop 3).take 3 = ["אמר", "רב", "עובד"]) else
  if p = «rav-hanan-b-ami» then decide ((attribution7.drop 6).take 4 = ["רב", "חנן", "בר", "אמי"]) else
  if p = «rabbi-pedat» then decide ((attribution7.drop 11).take 1 = ["פדת"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution7.drop 13).take 1 = ["יוחנן"]) else
  false

theorem actor_matters (i d : Prop) :
    (participant «rav-berona» = true ∧
     participant «rav» = true ∧
     participant «rav-hanan-b-ami» = true ∧
     participant «rabbi-pedat» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    ((bar True i d ∧ ¬bar False i d) ↔ i ∧ ¬d) := by
  refine ⟨by decide, ?_⟩
  unfold bar
  grind

theorem meadow (f i d : Prop) (h : caseOf «rav-berona» f i d) :
    (participant «rav-berona» = true ∧
     participant «rav» = true ∧
     participant «rav-hanan-b-ami» = true ∧
     participant «rabbi-pedat» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    (bar f i d ∧ bar (¬f) i d ∧ ¬bar f i False) := by
  refine ⟨by decide, ?_⟩
  have : «rav-berona» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold caseOf at h
  unfold bar
  grind

theorem no_actor_test :
    (participant «rav-berona» = true ∧
     participant «rav» = true ∧
     participant «rav-hanan-b-ami» = true ∧
     participant «rabbi-pedat» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    (¬∃ rule : Prop → Prop, ∀ p f i d, caseOf p f i d → (rule f ↔ bar f i d)) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨rule,h⟩
  have a := h «rav-berona» True False True (Or.inl ⟨rfl,trivial,id,trivial⟩)
  have b := h «rabbi-yochanan-b-napacha» True False False (Or.inr ⟨rfl,trivial,id,id⟩)
  simp [bar] at a b
  exact b a

end Talmud.IncidentalCooking
