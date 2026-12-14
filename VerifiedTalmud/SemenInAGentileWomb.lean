import VerifiedTalmud.Catalog
/-! 34b:3–4. The first flag marks semen of a Jew; the second marks that fewer than three days have passed, when it is surely impure. Only after three days; any later day exceeds the limit. -/
namespace Talmud.SemenInAGentileWomb
open Catalog

def paragraph3 : List String := ["אמר", "מר", "שכבת", "זרע", "של", "ישראל", "טמאה", "בכ\"מ", "אפי'", "במעי", "עובדת", "כוכבים", "תפשוט", "דבעי", "רב", "פפא", "דבעי", "רב", "פפא", "שכבת", "זרע", "של", "ישראל", "במעי", "עובדת", "כוכבים", "מהו"]
def paragraph4 : List String := ["בתוך", "ג'", "לא", "קמיבעיא", "ליה", "לרב", "פפא", "כי", "קמיבעיא", "ליה", "לאחר", "ג'", "מאי"]

def words : List String := paragraph3 ++ paragraph4
abbrev impureThere (jewishSemen withinThreeDays : Bool) := jewishSemen && withinThreeDays

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 13).take 3 = ["דבעי", "רב", "פפא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 19).take 8 = ["שכבת", "זרע", "של", "ישראל", "במעי", "עובדת", "כוכבים", "מהו"]) ∧
    (impureThere true w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (limit d : Nat) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 34).take 4 = ["כי", "קמיבעיא", "ליה", "לאחר"]) ∧
    (limit = 3 → d > limit → ¬ d ≤ 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SemenInAGentileWomb
