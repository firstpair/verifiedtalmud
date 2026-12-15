import VerifiedTalmud.Catalog
/-! 17a:15–16. The invalid decree needs no release. The valid one retains a route to release in either information state. Restrict the alternatives to a valid decree with either an identifiable or an unknown issuer. -/
namespace Talmud.ReleaseWhenTheIssuerIsUnknown
open Catalog

def paragraph15 : List String := ["אתא", "לבי", "מדרשא", "א\"ל", "שלו", "נידוי", "שלך", "אינו", "נידוי"]
def paragraph16 : List String := ["ומאי", "תקנתיה", "זיל", "לגביה", "דלישרי", "לך", "לא", "ידענא", "ליה", "אמרו", "ליה", "זיל", "לגבי", "נשיאה", "דלישרי", "לך", "דתניא", "נידוהו", "ואינו", "יודע", "מי", "נידהו", "ילך", "אצל", "נשיא", "ויתיר", "לו", "נדויו"]

def words : List String := paragraph15 ++ paragraph16
inductive Route61 where | issuer | nasi deriving DecidableEq
open Route61
abbrev route61 (valid known : Bool) := if valid then some (if known then issuer else nasi) else none

theorem textualCase (k : Bool) :
    ((words.drop 4).take 5 = ["שלו", "נידוי", "שלך", "אינו", "נידוי"]) ∧
    ((route61 true k).isSome = true ∧ route61 false k = none) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (k : Bool) :
    ((words.drop 11).take 4 = ["זיל", "לגביה", "דלישרי", "לך"] ∧
     (words.drop 26).take 11 = ["נידוהו", "ואינו", "יודע", "מי", "נידהו", "ילך", "אצל", "נשיא", "ויתיר", "לו", "נדויו"]) ∧
    (route61 true k = some nasi ↔ k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.ReleaseWhenTheIssuerIsUnknown
