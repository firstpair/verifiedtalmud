import VerifiedTalmud.Catalog
/-! 47b:8–10. Number the slaughter and the sprinkling by their order in the service. A true flag marks piggul intent. The statement says it neither brings into nor removes from liability for misuse. -/
namespace Talmud.SlaughterSanctifiesSprinklingFixes
open Catalog

def paragraph8 : List String := ["האי", "מאי", "אי", "אמרת", "בשלמא", "ר\"ע", "כרבי", "ס\"ל", "דאמר", "שחיטה", "מקדשא", "להו", "היינו", "דקאמר", "ר'", "עקיבא", "דקדשי", "להו", "בשחיטה", "ואתיא", "זריקה", "קבעה", "להו", "בפיגול"]
def paragraph9 : List String := ["אלא", "אי", "אמרת", "כר'", "אלעזר", "בר'", "שמעון", "ס\"ל", "דאמר", "זביחה", "לא", "מקדשא", "זריקת", "פיגול", "מי", "מקדשא"]
def paragraph10 : List String := ["והאמר", "רב", "גידל", "אמר", "רב", "זריקת", "פיגול", "אינה", "מביאה", "לידי", "מעיל'", "ואינה", "מוציאה", "מידי", "מעיל'"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev changesStatus (piggul : Bool) := !piggul

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 15).take 2 = ["עקיבא", "דקדשי"]) else
  if p = «rabi» then decide ((words.drop 6).take 1 = ["כרבי"]) else
  if p = «rav-giddel» then decide ((words.drop 41).take 4 = ["רב", "גידל", "אמר", "רב"]) else
  if p = «rav» then decide ((words.drop 42).take 3 = ["גידל", "אמר", "רב"]) else
  false

theorem textualCase (slaughter sprinkle : Nat) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rav-giddel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 16).take 8 = ["דקדשי", "להו", "בשחיטה", "ואתיא", "זריקה", "קבעה", "להו", "בפיגול"]) ∧
    (slaughter = 1 → sprinkle = slaughter + 1 → slaughter < sprinkle) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (p : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rav-giddel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 45).take 5 = ["זריקת", "פיגול", "אינה", "מביאה", "לידי"]) ∧
    (changesStatus p = false ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.SlaughterSanctifiesSprinklingFixes
