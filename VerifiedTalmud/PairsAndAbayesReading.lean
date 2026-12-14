import VerifiedTalmud.Catalog
/-! 110a:1–2. Each cup is a mitzva in its own right, so they are not counted as pairs. The first flag is an even number of cups; the second that each is a separate mitzva. One should not eat in pairs and drink in pairs and then attend to his needs even once, lest he be weakened. The first flag is eating and drinking in pairs; the second intimacy afterward. -/
namespace Talmud.PairsAndAbayesReading
open Catalog

def paragraph1 : List String := ["מצוה", "באפי", "נפשה", "הוא"]
def paragraph2 : List String := ["לא", "יעשה", "צרכיו", "תרי", "אמאי", "נמלך", "הוא", "אמר", "אביי", "הכי", "קאמר", "לא", "יאכל", "תרי", "וישתה", "תרי", "ולא", "יעשה", "צרכיו", "אפילו", "פעם", "אחת", "דילמא", "חליש", "ומיתרע"]

def words : List String := paragraph1 ++ paragraph2
abbrev pairsDanger (evenCups separateMitzva : Bool) := evenCups && !separateMitzva
abbrev avoid (inPairs intimacy : Bool) := inPairs || intimacy

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 11).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 4 = ["מצוה", "באפי", "נפשה", "הוא"]) ∧
    (pairsDanger e true = false ∧ pairsDanger true false = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (p : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 11).take 15 = ["אמר", "אביי", "הכי", "קאמר", "לא", "יאכל", "תרי", "וישתה", "תרי", "ולא", "יעשה", "צרכיו", "אפילו", "פעם", "אחת"]) ∧
    (avoid p true = true ∧ avoid p false = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.PairsAndAbayesReading
