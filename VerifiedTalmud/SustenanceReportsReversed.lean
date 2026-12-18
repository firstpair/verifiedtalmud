import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SustenanceReportsReversed
open Catalog
set_option autoImplicit false

def reports (p : Person) (r i : Prop) := (p=«rav-dimi» ∧ r ∧ ¬i) ∨ (p=«ravin» ∧ i ∧ ¬r)

def attribution9 : List String := ["מאי", "הוה", "עלה", "כי", "אתא", "רב", "דימי", "אמר", "מעשה", "בא", "לפני", "רבי", "בבית", "שערים", "ופסק", "לה", "מזונות", "לפני", "רבי", "ישמעאל", "בצפורי", "ולא", "פסק", "לה", "מזונות", "תהי", "בה", "רבי", "יוחנן", "וכי", "מה", "ראה", "רבי", "ישמעאל", "שלא", "פסק", "לה", "מזונות", "הא", "לא", "נחלקו", "בני", "כהנים", "גדולים", "וחנן", "אלא", "לענין", "שבועה", "אבל", "מזוני", "יהבינן", "לה"]
def attribution10 : List String := ["א\"ל", "רב", "שמן", "בר", "אבא", "כבר", "תרגמה", "רבינו", "שמואל", "בבבל", "כששמעו", "בו", "שמת", "א\"ל", "פתריתו", "בה", "כולי", "האי"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution9.drop 25).take 4 = ["תהי", "בה", "רבי", "יוחנן"]) else
  if p = «shmuel-(amora)» then decide ((attribution10.drop 6).take 3 = ["תרגמה", "רבינו", "שמואל"]) else
  false

theorem common (r i : Prop) (h : reports «rav-dimi» r i ∨ reports «ravin» r i) : (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «shmuel-(amora)» = true) ∧
    (r≠i ∧ ¬(r ∧ i)) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rav-dimi» ≠ «ravin» := by decide
  unfold reports at *
  grind

theorem identify (r i : Prop) (h : r≠i) : (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «shmuel-(amora)» = true) ∧
    ((reports «rav-dimi» r i ↔ r) ∧ (reports «ravin» r i ↔ i)) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rav-dimi» ≠ «ravin» := by decide
  unfold reports at *
  grind

end Talmud.SustenanceReportsReversed
