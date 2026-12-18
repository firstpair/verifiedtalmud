import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.LineageDistinctions
open Catalog
set_option autoImplicit false

def model (p : Person) (m k f : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((k ↔ m) ∧ (f → k))

def attribution11 : List String := ["א\"ר", "יוחנן", "משום", "ר'", "שמעון", "בן", "יוחי", "אמר", "קרא", "(דברים", "ז,", "ד)", "כי", "יסיר", "את", "בנך", "מאחרי", "בנך", "מישראלית", "קרוי", "בנך", "ואין", "בנך", "הבא", "מן", "העובדת", "כוכבים", "קרוי", "בנך", "אלא", "בנה"]
def attribution12 : List String := ["אמר", "רבינא", "ש\"מ", "בן", "בתך", "הבא", "מן", "העובד", "כוכבים", "קרוי", "בנך", "לימא", "קסבר", "רבינא", "עובד", "כוכבי'", "ועבד", "הבא", "על", "בת", "ישראל", "הולד", "כשר", "נהי", "דממזר", "לא", "הוי", "כשר", "נמי", "לא", "הוי", "ישראל", "פסול", "מיקרי"]

def participant (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((attribution11.drop 3).take 4 = ["ר'", "שמעון", "בן", "יוחי"]) else
  if p = «ravina-unspecified» then decide ((attribution12.drop 0).take 2 = ["אמר", "רבינא"]) else
  false

theorem limit (m k f : Prop) (x : model «rabbi-yochanan-b-napacha» m k f) (h : m) : (participant «shimon-bar-yochai» = true ∧
     participant «ravina-unspecified» = true) ∧
    (k ∧ model «rabbi-yochanan-b-napacha» m k False ∧ model «rabbi-yochanan-b-napacha» m k True) := by
  refine ⟨by decide, ?_⟩
  unfold model at *
  grind

theorem direction (m k f : Prop) (x : model «rabbi-yochanan-b-napacha» m k f) (y : ¬m) : (participant «shimon-bar-yochai» = true ∧
     participant «ravina-unspecified» = true) ∧
    (¬k ∧ ¬f) := by
  refine ⟨by decide, ?_⟩
  unfold model at *
  grind

end Talmud.LineageDistinctions
