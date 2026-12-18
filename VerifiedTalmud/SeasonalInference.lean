import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SeasonalInference
open Catalog
set_option autoImplicit false

def narrow (p : Person) (w r c : Prop) := p=«shmuel-(amora)» ∧ ((c → w ∧ r))

def attribution10 : List String := ["אמר", "רב", "יהודה", "אמר", "שמואל", "עושין", "מדורה", "לחיה", "בשבת", "(בימות", "הגשמים)", "סבור", "מינה", "לחיה", "אין", "לחולה", "לא", "בימות", "הגשמים", "אין", "בימות", "החמה", "לא", "(ולא", "היא", "ל\"ש", "חיה", "ול\"ש", "חולה", "ל\"ש", "בימות", "הגשמים", "ול\"ש", "בימות", "החמה", "מדאתמר)", "אמר", "רב", "חייא", "בר", "אבין", "אמר", "שמואל", "הקיז", "דם", "ונצטנן", "עושין", "לו", "מדורה", "אפי'", "בתקופת", "תמוז"]

def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution10.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «rav-hiyya-b-avin» then decide ((attribution10.drop 37).take 4 = ["רב", "חייא", "בר", "אבין"]) else
  false

theorem summer (w r : Prop) (x : ¬w) (y : ¬r) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rav-hiyya-b-avin» = true) ∧
    (¬narrow «shmuel-(amora)» w r True ∧ ¬(w ∨ r)) := by
  refine ⟨by decide, ?_⟩
  unfold narrow at *
  grind

theorem split (w r c : Prop) (x : c) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rav-hiyya-b-avin» = true) ∧
    (¬narrow «shmuel-(amora)» w r c ↔ ¬w ∨ ¬r) := by
  refine ⟨by decide, ?_⟩
  unfold narrow at *
  grind

end Talmud.SeasonalInference
