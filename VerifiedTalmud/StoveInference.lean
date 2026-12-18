import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.StoveInference
open Catalog
set_option autoImplicit false

def list (p : Person) (c l t : Prop) := p=«rav-safra» ∧ ((c → l ∧ t) ∧ t)

def attribution8 : List String := ["תא", "שמע", "דאמר", "רב", "ספרא", "אמר", "רב", "חייא", "קטמה", "ונתלבתה", "סומכין", "לה", "ומקיימין", "עליה", "ונוטלין", "ממנה", "ומחזירין", "לה", "שמע", "מינה", "לסמוך", "נמי", "קטמה", "אין", "לא", "קטמה", "לא", "ולטעמיך", "נוטלין", "ממנה", "דקתני", "קטמה", "אין", "לא", "קטמה", "לא", "אלא", "תנא", "נוטלין", "משום", "מחזירין", "הכא", "נמי", "תנא", "סומכין", "משום", "מקיימין"]

def participant (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((attribution8.drop 6).take 2 = ["רב", "חייא"]) else
  false

theorem decline (c l t : Prop) (x : list «rav-safra» c l t) (q : ¬c) : (participant «rabbi-chiyya» = true) ∧
    (t ∧ ¬(t → c) ∧ list «rav-safra» c (¬l) t) := by
  refine ⟨by decide, ?_⟩
  unfold list at *
  grind

theorem room (c t : Prop) : (participant «rabbi-chiyya» = true) ∧
    ((list «rav-safra» c True t ∧ list «rav-safra» c False t) ↔ ¬c ∧ t) := by
  refine ⟨by decide, ?_⟩
  unfold list at *
  grind

end Talmud.StoveInference
