import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.TwoIndependentRulings
open Catalog

/- SOURCE: Bava Metzia 38b:7–9.
MODELING: Model Samuel’s paired approvals and the proposed objection that preservation of capital explains one without the other. Shared denotes one sufficient rationale. -/

def pair (p : Person) (sale : Prop) (management : Prop) := p=«shmuel-(amora)» ∧ sale ∧ management

def separatePaths (sale : Prop) (management : Prop) (loss : Prop) (shared : Prop) := (loss → sale) ∧ (shared → sale ∧ management)

def attribution8 : List String := ["וממאי", "דלמא", "עד", "כאן", "לא", "קאמר", "רבן", "שמעון", "בן", "גמליאל", "הכא", "אלא", "משום", "דקא", "כליא", "קרנא", "אבל", "התם", "הכי", "נמי", "דאין", "מורידין", "ועד", "כאן", "לא", "קאמרי", "רבנן", "הכא", "אלא", "אי", "כרב", "כהנא", "אי", "כרב", "נחמן", "בר", "יצחק", "אבל", "התם", "הכי", "נמי", "דמורידין"]
def attribution9 : List String := ["למימרא", "דתרי", "טעמי", "נינהו", "והאמר", "רב", "יהודה", "אמר", "שמואל", "הלכה", "כרבן", "שמעון", "ב\"ג", "ואמר", "שמואל", "מורידין", "קרוב", "לנכסי", "שבוי", "לאו", "משום", "דחד", "טעמא", "הוא", "לא", "תרי", "טעמי", "נינהו"]

def participant (p : Person) : Bool :=
  if p = «rav-kahana-unspecified-bavli» then decide ((attribution8.drop 30).take 2 = ["כרב", "כהנא"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((attribution8.drop 33).take 4 = ["כרב", "נחמן", "בר", "יצחק"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution9.drop 5).take 2 = ["רב", "יהודה"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((attribution9.drop 10).take 3 = ["כרבן", "שמעון", "ב\"ג"]) else
  false

theorem noCommonNecessity (sale : Prop) (management : Prop) : (participant «rav-kahana-unspecified-bavli» = true ∧
     participant «rav-nahman-b-yitzhak» = true ∧
     participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rabban-shimon-b-gamliel-(ii)» = true) ∧
    (pair «shmuel-(amora)» sale management → separatePaths sale management True False) := by
  refine ⟨by decide, ?_⟩
  unfold pair separatePaths at *
  grind

theorem transferGap (sale : Prop) (loss : Prop) (shared : Prop) : (participant «rav-kahana-unspecified-bavli» = true ∧
     participant «rav-nahman-b-yitzhak» = true ∧
     participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rabban-shimon-b-gamliel-(ii)» = true) ∧
    (sale → loss → (separatePaths sale False loss shared ↔ ¬shared)) := by
  refine ⟨by decide, ?_⟩
  unfold separatePaths at *
  grind

end Talmud.TwoIndependentRulings
