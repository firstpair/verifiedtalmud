import VerifiedTalmud.Catalog
/-! 24a:16–17. In the discussion of Shimon ben Elazar, distinguish exposed vessels from those apparently placed for safekeeping. Apply Rav Pappa’s case to a site originally expected to remain undisturbed. Clearing threatens a stored vessel. -/
namespace Talmud.ClearingTheDumpAfterConcealment
open Catalog

def paragraph16 : List String := ["אלא", "לעולם", "רשב\"א", "היא", "ואפי'", "ברוב", "ישראל", "נמי", "והכא", "במאי", "עסקי'", "בטמון", "אי", "בטמון", "מאי", "עבידתיה", "גביה", "והתנן", "מצא", "כלי", "באשפה", "מכוסה", "לא", "יגע", "בו", "מגולה", "נוטל", "ומכריז"]
def paragraph17 : List String := ["כדאמר", "רב", "פפא", "באשפה", "שאינה", "עשויה", "לפנות", "ונמלך", "עליה", "לפנותה", "הכא", "נמי", "באשפה", "שאינה", "עשויה", "לפנות", "ונמלך", "עליה", "לפנותה"]

def words : List String := paragraph16 ++ paragraph17
abbrev announce (covered clearance : Bool) := !covered || clearance

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 2).take 1 = ["רשב\"א"]) else
  if p = «rav-pappa» then decide ((words.drop 29).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 2).take 2 = ["רשב\"א", "היא"] ∧
     (words.drop 18).take 10 = ["מצא", "כלי", "באשפה", "מכוסה", "לא", "יגע", "בו", "מגולה", "נוטל", "ומכריז"]) ∧
    (announce c false = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 28).take 10 = ["כדאמר", "רב", "פפא", "באשפה", "שאינה", "עשויה", "לפנות", "ונמלך", "עליה", "לפנותה"]) ∧
    (announce c true ≠ announce c false ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.ClearingTheDumpAfterConcealment
