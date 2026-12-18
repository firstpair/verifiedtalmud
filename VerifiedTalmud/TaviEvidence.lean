import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.TaviEvidence
open Catalog
set_option autoImplicit false

def explained (teacher sleeper : Person) (exempt valid : Prop) :=
  teacher = «rabban-gamliel» ∧ sleeper = «tavi» ∧ (exempt ∨ valid)

def attribution10 : List String := ["מתני׳", "הישן", "תחת", "המטה", "בסוכה", "לא", "יצא", "ידי", "חובתו", "אמר", "ר'", "יהודה", "נוהגין", "היינו", "שהיינו", "ישנים", "תחת", "המטה", "בפני", "הזקנים", "ולא", "אמרו", "לנו", "דבר"]
def attribution11 : List String := ["אמר", "רבי", "שמעון", "מעשה", "בטבי", "עבדו", "של", "רבן", "גמליאל", "שהיה", "ישן", "תחת", "המטה", "ואמר", "להן", "רבן", "גמליאל", "לזקנים", "ראיתם", "טבי", "עבדי", "שהוא", "תלמיד", "חכם", "ויודע", "שעבדים", "פטורין", "מן", "הסוכה", "לפיכך", "ישן", "הוא", "תחת", "המטה", "ולפי", "דרכינו", "למדנו", "שהישן", "תחת", "המטה", "לא", "יצא", "ידי", "חובתו:"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((attribution10.drop 10).take 2 = ["ר'", "יהודה"]) else
  if p = «shimon-bar-yochai» then decide ((attribution11.drop 1).take 2 = ["רבי", "שמעון"]) else
  false

theorem observation (v : Prop) : (participant «rabbi-yehudah-b-ilai» = true ∧
     participant «shimon-bar-yochai» = true) ∧
    (explained «rabban-gamliel» «tavi» True v) := by
  refine ⟨by decide, ?_⟩
  simp [explained]

theorem explanatory_force (v : Prop) :
    (participant «rabbi-yehudah-b-ilai» = true ∧
     participant «shimon-bar-yochai» = true) ∧
    (explained «rabban-gamliel» «tavi» True v ∧
      ¬explained «rabban-gamliel» «tavi» False v ↔ ¬v) := by
  refine ⟨by decide, ?_⟩
  simp [explained]

end Talmud.TaviEvidence
