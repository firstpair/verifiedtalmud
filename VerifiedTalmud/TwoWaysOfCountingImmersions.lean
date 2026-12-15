import VerifiedTalmud.Catalog
/-! 30a:7–10. Within the examples at issue, model Beit Hillel’s cutoff by whether the immersion precedes permission to resume relations. Use connection to childbirth as the criterion for this part of Beit Shammai’s enumeration. Exclusion from a count says nothing about obligation. -/
namespace Talmud.TwoWaysOfCountingImmersions
open Catalog

def paragraph7 : List String := ["והאיכא", "טבילת", "זבה"]
def paragraph8 : List String := ["דלפני", "תשמיש", "קחשיב", "דלאחר", "תשמיש", "לא", "קחשיב"]
def paragraph9 : List String := ["ולב\"ש", "דחשיב", "דלאחר", "תשמיש", "ניחשוב", "נמי", "טבילת", "זבה", "בלידה", "קמיירי", "בזיבה", "לא", "קמיירי"]
def paragraph10 : List String := ["והאיכא", "יולדת", "בזוב", "יולדת", "בזוב", "קחשיב", "זיבה", "גרידתא", "לא", "קחשיב"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10
abbrev hillelCount (before : Bool) := before
abbrev shammaiCount (birthLinked : Bool) := birthLinked

theorem textualCase (b : Bool) :
    ((words.drop 0).take 3 = ["והאיכא", "טבילת", "זבה"] ∧
     (words.drop 3).take 7 = ["דלפני", "תשמיש", "קחשיב", "דלאחר", "תשמיש", "לא", "קחשיב"] ∧
     (words.drop 10).take 4 = ["ולב\"ש", "דחשיב", "דלאחר", "תשמיש"]) ∧
    ((shammaiCount true = true ∧ hillelCount b = false) ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    ((words.drop 18).take 5 = ["בלידה", "קמיירי", "בזיבה", "לא", "קמיירי"] ∧
     (words.drop 26).take 7 = ["יולדת", "בזוב", "קחשיב", "זיבה", "גרידתא", "לא", "קחשיב"]) ∧
    (shammaiCount true = true ∧ shammaiCount false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoWaysOfCountingImmersions
