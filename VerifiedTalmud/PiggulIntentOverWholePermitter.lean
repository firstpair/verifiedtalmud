import VerifiedTalmud.Catalog
/-! 16b:26–27. The first flag marks intent during the whole permitting factor, the second intent for a full measure. With both, the Rabbis too may hold it piggul. The first flag marks intent completed to a full measure in the same rite, the second intent for half an olive-bulk of each loaf. When he completed it in the same rite, Rabbi too may disqualify it. -/
namespace Talmud.PiggulIntentOverWholePermitter
open Catalog

def paragraph26 : List String := ["ועד", "כאן", "לא", "קא", "אמרי", "רבנן", "התם", "אלא", "דלא", "חישב", "ביה", "בכוליה", "מתיר", "אבל", "הכא", "דחישב", "ביה", "בכוליה", "מתיר", "ה\"נ", "דפגיל"]
def paragraph27 : List String := ["ועד", "כאן", "לא", "קא", "אמר", "רבי", "התם", "אלא", "דלא", "הדר", "מלייה", "מאותה", "עבודה", "אבל", "הכא", "דהדר", "מלייה", "מאותה", "עבודה", "הכי", "נמי", "דפסיל"]

def words : List String := paragraph26 ++ paragraph27
abbrev piggulRabbis (wholePermitter fullMeasure : Bool) := wholePermitter && fullMeasure
abbrev disqualified (completedSameRite halfEach : Bool) := completedSameRite && halfEach

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 24).take 4 = ["קא", "אמר", "רבי", "התם"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 13).take 8 = ["אבל", "הכא", "דחישב", "ביה", "בכוליה", "מתיר", "ה\"נ", "דפגיל"]) ∧
    (piggulRabbis true true = true ∧ piggulRabbis false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 34).take 9 = ["אבל", "הכא", "דהדר", "מלייה", "מאותה", "עבודה", "הכי", "נמי", "דפסיל"]) ∧
    (disqualified true true = true ∧ disqualified false h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.PiggulIntentOverWholePermitter
