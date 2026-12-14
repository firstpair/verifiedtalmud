import VerifiedTalmud.Catalog
/-! 12b:1. That her father had accepted betrothal for her when she was small. Yehudit is not linked, since the catalog entry of that name is not clearly hers. The second flag marks confirmation beyond the mother’s claim. -/
namespace Talmud.MotherCannotForbidHer
open Catalog

def words : List String := ["לאו", "היינו", "דיהודית", "דביתהו", "דרבי", "חייא", "דהוית", "לה", "צער", "לידה", "אמרה", "ליה", "אמרה", "לי", "אם", "קיבל", "ביך", "אבוך", "קידושי", "כי", "זוטרת", "אמר", "לה", "לאו", "כל", "כמינה", "דאימך", "דאסרת", "ליך", "עילואי"]

abbrev earlierBetrothal (fatherAccepted wasMinor : Bool) := fatherAccepted && wasMinor
abbrev forbiddenToHusband (motherClaims confirmed : Bool) := motherClaims && confirmed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 3).take 3 = ["דביתהו", "דרבי", "חייא"]) else
  false

theorem textualCase (f m : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 15).take 6 = ["קיבל", "ביך", "אבוך", "קידושי", "כי", "זוטרת"]) ∧
    (earlierBetrothal f m = true ↔ f = true ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases m <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 23).take 7 = ["לאו", "כל", "כמינה", "דאימך", "דאסרת", "ליך", "עילואי"]) ∧
    (forbiddenToHusband true c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.MotherCannotForbidHer
