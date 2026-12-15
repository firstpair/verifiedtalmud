import VerifiedTalmud.Catalog
/-! 34a:9–10. Consider only the proposed duty of women in this argument. Abaye identifies a potential inference from ordinary dwelling with one’s spouse. Compare the inference with and without the exclusion. -/
namespace Talmud.AbayesDwellingAnalogyAndTheSukkah
open Catalog

def paragraph9 : List String := ["והרי", "סוכה", "דמצות", "עשה", "שהזמן", "גרמא", "דכתיב", "(ויקרא", "כג,", "מב)", "בסוכות", "תשבו", "שבעת", "ימים", "טעמא", "דכתב", "רחמנא", "האזרח", "להוציא", "את", "הנשים", "הא", "לאו", "הכי", "נשים", "חייבות"]
def paragraph10 : List String := ["אמר", "אביי", "איצטריך", "סלקא", "דעתך", "אמינא", "הואיל", "דכתיב", "בסוכות", "תשבו", "תשבו", "כעין", "תדורו", "מה", "דירה", "איש", "ואשתו", "אף", "סוכה", "איש", "ואשתו"]

def words : List String := paragraph9 ++ paragraph10
abbrev inferredDuty (household explicitExclusion : Bool) := household && !explicitExclusion

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 27).take 1 = ["אביי"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 14).take 7 = ["טעמא", "דכתב", "רחמנא", "האזרח", "להוציא", "את", "הנשים"]) ∧
    (inferredDuty h true = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 26).take 3 = ["אמר", "אביי", "איצטריך"] ∧
     (words.drop 39).take 8 = ["מה", "דירה", "איש", "ואשתו", "אף", "סוכה", "איש", "ואשתו"]) ∧
    ((inferredDuty h false ≠ inferredDuty h true) ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.AbayesDwellingAnalogyAndTheSukkah
