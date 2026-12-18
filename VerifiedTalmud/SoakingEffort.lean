import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 79a:5. Rav Naḥman reports Rabba bar Avuha’s explanation of why dye ingredients are treated differently before soaking.
MODEL: Assume a sample needs less than a small cloth. Use equivalent dye capacity and model preparation effort as an extra threshold.
-/
namespace Talmud.SoakingEffort
open Catalog

def worth (v : Person) (ready : Prop) (sample cloth amount : Nat) :=
  v=«rabbah-b-avuha» ∧ sample≤amount ∧ (ready ∨ cloth≤amount)

def attribution5 : List String := ["ולא", "שני", "בין", "מעובד", "לשאינו", "מעובד", "איתיביה", "המוציא", "סמנין", "שרוין", "כדי", "לצבוע", "בהן", "דוגמא", "לאירא", "ואילו", "בסמנין", "שאינן", "שרוין", "תנן", "קליפי", "אגוזים", "וקליפי", "רמונין", "סטיס", "ופואה", "כדי", "לצבוע", "בהן", "בגד", "קטן", "[לפי]", "סבכה", "הא", "איתמר", "עלה", "אמר", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה", "לפי", "שאין", "אדם", "טורח", "לשרות", "סמנין", "לצבוע", "בהן", "דוגמא", "לאירא"]

def participant (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((attribution5.drop 37).take 2 = ["רב", "נחמן"]) else
  false

theorem interval (s c a : Nat) :
    (participant «rav-nachman-b-yaakov» = true) ∧
    ((worth «rabbah-b-avuha» True s c a ∧ ¬worth «rabbah-b-avuha» False s c a) ↔ s≤a ∧ a<c) := by
  refine ⟨by decide, ?_⟩
  simp [worth]; omega

theorem leastAddition (s c a d : Nat) (x : worth «rabbah-b-avuha» True s c a) :
    (participant «rav-nachman-b-yaakov» = true) ∧
    (worth «rabbah-b-avuha» False s c (a+d) ↔ c-a≤d) := by
  refine ⟨by decide, ?_⟩
  simp [worth] at *; omega

end Talmud.SoakingEffort
