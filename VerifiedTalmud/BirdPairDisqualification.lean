import VerifiedTalmud.Catalog
/-! 27b:24–28a:1. Disqualification when the means of the person change. -/
namespace Talmud.BirdPairDisqualification
open Catalog

def first : List String := ["אמר", "ר'", "אלעזר", "אמר", "רבי", "אושעיא", "מטמא", "מקדש", "עשיר", "שהפריש", "קן"]
def rest : List String := ["לכבשתו", "והעני", "הואיל", "ונדחה", "ידחה"]

def usable (a b : Person) (richThen richNow : Bool) := decide ((a,b) = («rabbi-elazar-b-pedat»,«rabbi-oshaya»)) && !richThen && !richNow
theorem across : first.getLast? = some "קן" ∧ rest.take 2 = ["לכבשתו","והעני"] ∧
    usable «rabbi-elazar-b-pedat» «rabbi-oshaya» true false = false := by decide
theorem persistence (current : Bool) : usable «rabbi-elazar-b-pedat» «rabbi-oshaya» true current = false := by cases current <;> decide
theorem difference (was now : Bool) : usable «rabbi-elazar-b-pedat» «rabbi-oshaya» was now ≠ (!now) ↔ was = true ∧ now = false := by
  cases was <;> cases now <;> decide

end Talmud.BirdPairDisqualification
