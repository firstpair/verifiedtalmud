import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 117b:7–10. A true flag marks a change to the sturdier material, such as unhewn stone for hewn. The upper owner is heard exactly where the lower one is not, since his change must lighten the load. -/
namespace Talmud.LowerAndUpperBuilders
open Catalog

def paragraph7 : List String := ["אמר", "רב", "אחא", "בר", "אדא", "משמיה", "דעולא", "תחתון", "הבא", "לשנות", "בגויל", "שומעין", "לו", "בגזית", "אין", "שומעין", "לו"]
def paragraph8 : List String := ["בכפיסין", "שומעין", "לו", "בלבנים", "אין", "שומעין", "לו", "לסכך", "בארזים", "שומעין", "לו", "בשקמים", "אין", "שומעין", "לו"]
def paragraph9 : List String := ["למעט", "בחלונות", "שומעין", "לו", "להרבות", "בחלונות", "אין", "שומעין", "לו", "להגביה", "אין", "שומעין", "לו", "למעט", "שומעין", "לו"]
def paragraph10 : List String := ["עליון", "שבא", "לשנות", "בגזית", "שומעין", "לו", "בגויל", "אין", "שומעין", "לו"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10
abbrev lowerHeard (sturdier : Bool) := sturdier
abbrev upperHeard (sturdier : Bool) := !sturdier

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-adda» then decide ((words.drop 1).take 4 = ["רב", "אחא", "בר", "אדא"]) else
  if p = «ulla» then decide ((words.drop 6).take 1 = ["דעולא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-aha-b-adda» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 7).take 10 = ["תחתון", "הבא", "לשנות", "בגויל", "שומעין", "לו", "בגזית", "אין", "שומעין", "לו"]) ∧
    (lowerHeard s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-aha-b-adda» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 48).take 10 = ["עליון", "שבא", "לשנות", "בגזית", "שומעין", "לו", "בגויל", "אין", "שומעין", "לו"]) ∧
    (upperHeard s = true ↔ lowerHeard s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.LowerAndUpperBuilders
