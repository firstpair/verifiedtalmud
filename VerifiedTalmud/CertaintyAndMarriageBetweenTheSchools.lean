import VerifiedTalmud.Catalog
/-! 14b:7–10. Compare a blanket refusal with the case distinction that follows. Treat the school names as collective designations. True denotes a definite impediment for the school concerned. Uncertainty alone does not occasion refusal under this report. -/
namespace Talmud.CertaintyAndMarriageBetweenTheSchools
open Catalog

def paragraph7 : List String := ["ת\"ש", "אע\"פ", "שנחלקו", "ב\"ש", "וב\"ה", "בצרות", "ובאחיות"]
def paragraph8 : List String := ["בגט", "ישן", "ובספק", "אשת", "איש", "ובמגרש", "את", "אשתו", "ולנה", "עמו", "בפונדק"]
def paragraph9 : List String := ["בכסף", "ובשוה", "כסף", "בפרוטה", "ובשוה", "פרוטה"]
def paragraph10 : List String := ["לא", "נמנעו", "ב\"ש", "מלישא", "נשים", "מבית", "הלל", "ולא", "ב\"ה", "מבית", "שמאי", "ללמדך", "שחיבה", "וריעות", "נוהגים", "זה", "בזה", "לקיים", "מה", "שנאמר", "(זכריה", "ח,", "יט)", "האמת", "והשלום", "אהבו", "ר\"ש", "אומר", "נמנעו", "הן", "מן", "הודאי", "ולא", "נמנעו", "מן", "הספק"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10
abbrev refrain (certain : Bool) := certain

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 50).take 1 = ["ר\"ש"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 1).take 4 = ["אע\"פ", "שנחלקו", "ב\"ש", "וב\"ה"] ∧
     (words.drop 24).take 11 = ["לא", "נמנעו", "ב\"ש", "מלישא", "נשים", "מבית", "הלל", "ולא", "ב\"ה", "מבית", "שמאי"]) ∧
    (¬ ∀ c : Bool, refrain c = true) := by
  refine ⟨by decide, ?_⟩
  intro h; have h₀ := h false; contradiction

theorem consequence (c : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 50).take 10 = ["ר\"ש", "אומר", "נמנעו", "הן", "מן", "הודאי", "ולא", "נמנעו", "מן", "הספק"]) ∧
    (refrain c ≠ false ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.CertaintyAndMarriageBetweenTheSchools
