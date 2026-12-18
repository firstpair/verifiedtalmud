import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.RemovalSchedules
open Catalog
set_option autoImplicit false

def comparison (p : Person) (t m a : Prop) := p=«rabbi-meir» ∧ (m ∧ (a ↔ t))

def attribution2 : List String := ["גמ׳", "תניא", "ר\"א", "בר", "צדוק", "אומר", "פעם", "אחת", "שבת", "אבא", "ביבנה", "וחל", "ארבעה", "עשר", "להיות", "בשבת", "ובא", "זונין", "ממונה", "של", "ר\"ג", "ואמר", "הגיע", "עת", "לבער", "את", "החמץ", "והלכתי", "אחר", "אבא", "וביערנו", "את", "החמץ:"]

def participant (p : Person) : Bool :=
  if p = «zunin» then decide ((attribution2.drop 17).take 1 = ["זונין"]) else
  if p = «rabban-gamliel» then decide ((attribution2.drop 20).take 1 = ["ר\"ג"]) else
  false

theorem convergence (t m a : Prop) (x : comparison «rabbi-meir» t m a) : (participant «zunin» = true ∧
     participant «rabban-gamliel» = true) ∧
    ((m ↔ a) ↔ t) := by
  refine ⟨by decide, ?_⟩
  unfold comparison at *
  grind

theorem incident (t m a : Prop) (x : comparison «rabbi-meir» t m a) (h : ¬a) : (participant «zunin» = true ∧
     participant «rabban-gamliel» = true) ∧
    (¬t ∧ m) := by
  refine ⟨by decide, ?_⟩
  unfold comparison at *
  grind

end Talmud.RemovalSchedules
