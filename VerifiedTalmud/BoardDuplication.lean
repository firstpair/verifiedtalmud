import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.BoardDuplication
open Catalog

/- SOURCE: Sukkah 15a:6–7.
MODELING: Represent Yohanan's account of Meir's earlier prohibition by the utensils concern for planed boards. Compare explanation by the same roof decree as the later clause. -/

def earlier (p : Person) (planed : Prop) (utensils : Prop) := p=«rabbi-yochanan-b-napacha» ∧ planed ∧ utensils

def later (roof : Prop) := roof

def attribution6 : List String := ["מאי", "קמ\"ל", "דר\"מ", "אית", "ליה", "גזרת", "תקרה", "ור\"י", "לית", "ליה", "גזרת", "תקרה", "והא", "אפליגו", "בה", "חדא", "זימנא", "דתנן", "מסככין", "בנסרים", "דברי", "ר'", "יהודה", "ורבי", "מאיר", "אוסר"]
def attribution7 : List String := ["א\"ר", "חייא", "בר", "אבא", "א\"ר", "יוחנן", "רישא", "בנסרים", "משופין", "עסקינן", "ומשום", "גזרת", "כלים", "נגעו", "בה"]

def participant (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((attribution6.drop 23).take 2 = ["ורבי", "מאיר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((attribution6.drop 21).take 2 = ["ר'", "יהודה"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((attribution7.drop 1).take 3 = ["חייא", "בר", "אבא"]) else
  false

theorem apparentRepetition (planed : Prop) (utensils : Prop) (roof : Prop) : (participant «rabbi-meir» = true ∧
     participant «rabbi-yehudah-b-ilai» = true ∧
     participant «rabbi-chiyya-b-abba» = true) ∧
    (earlier «rabbi-yochanan-b-napacha» planed utensils ∧ ¬later roof ↔ planed ∧ utensils ∧ ¬roof) := by
  refine ⟨by decide, ?_⟩
  unfold earlier later at *
  grind

theorem identicalDecisions (utensils : Prop) (roof : Prop) : (participant «rabbi-meir» = true ∧
     participant «rabbi-yehudah-b-ilai» = true ∧
     participant «rabbi-chiyya-b-abba» = true) ∧
    ((∀ b : Prop, earlier «rabbi-yochanan-b-napacha» b utensils ↔ later roof) ↔ ¬utensils ∧ ¬roof) := by
  refine ⟨by decide, ?_⟩
  unfold earlier later
  constructor
  · intro h; have h₁ := h False; have h₂ := h True; grind
  · grind

end Talmud.BoardDuplication
