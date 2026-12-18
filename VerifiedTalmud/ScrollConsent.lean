import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ScrollConsent
open Catalog
set_option autoImplicit false

def voluntary (p : Person) (t a b : Prop) := p=«shmuel-(amora)» ∧ (t ∧ a ∧ b)

def attribution5 : List String := ["א\"ל", "אביי", "לרב", "יוסף", "הא", "דרב", "יהודה", "דשמואל", "היא", "דתנן", "וכתבי", "הקודש", "אע\"פ", "ששניהם", "רוצים", "לא", "יחלוקו", "ואמר", "שמואל", "לא", "שנו", "אלא", "בכרך", "אחד", "אבל", "בשני", "כריכות", "חולקין", "ואי", "ס\"ד", "לית", "דינא", "דגוד", "או", "אגוד", "מאי", "איריא", "בכרך", "אחד", "אפילו", "בשני", "כריכין", "נמי"]
def attribution6 : List String := ["תרגמא", "רב", "שלמן", "בששניהן", "רוצין"]

def participant (p : Person) : Bool :=
  if p = «abaye» then decide ((attribution5.drop 1).take 1 = ["אביי"]) else
  if p = «rav-yosef-b-chiyya» then decide ((attribution5.drop 2).take 2 = ["לרב", "יוסף"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution5.drop 5).take 2 = ["דרב", "יהודה"]) else
  if p = «rav-shalman» then decide ((attribution6.drop 1).take 2 = ["רב", "שלמן"]) else
  false

theorem contrast (t a : Prop) : (participant «abaye» = true ∧
     participant «rav-yosef-b-chiyya» = true ∧
     participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rav-shalman» = true) ∧
    ((¬ voluntary «shmuel-(amora)» t a False ∧ voluntary «shmuel-(amora)» t a True) ↔ t ∧ a) := by
  refine ⟨by decide, ?_⟩
  unfold voluntary at *
  grind

theorem indeterminate (f : Prop) : (participant «abaye» = true ∧
     participant «rav-yosef-b-chiyya» = true ∧
     participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rav-shalman» = true) ∧
    ((∀ a b : Prop, a → b → (voluntary «shmuel-(amora)» True a b ↔ (a ∧ b ∨ f))) ∧ ((voluntary «shmuel-(amora)» True True False ↔ (True ∧ False ∨ f)) ↔ ¬f)) := by
  refine ⟨by decide, ?_⟩
  unfold voluntary
  constructor
  · intro a b x y
    grind
  · grind

end Talmud.ScrollConsent
