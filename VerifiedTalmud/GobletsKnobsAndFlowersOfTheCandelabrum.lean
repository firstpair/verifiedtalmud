import VerifiedTalmud.Catalog
/-! 28b:15–17. Four goblets on the shaft and three on each of the six branches make twenty-two, the number the baraita gives. Twenty-two goblets, eleven knobs and nine flowers are counted, and the absence of any one invalidates the Candelabrum. -/
namespace Talmud.GobletsKnobsAndFlowersOfTheCandelabrum
open Catalog

def paragraph15 : List String := ["וגביעין", "למה", "הן", "דומין", "כמין", "כוסות", "אלכסנדריים", "כפתורים", "למה", "הן", "דומין", "כמין", "תפוחי", "הכרתיים", "פרחים", "למה", "הן", "דומין", "כמין", "פרחי", "העמודין", "ונמצאו", "גביעין", "עשרים", "ושנים", "כפתורים", "אחד", "עשר", "פרחים", "תשעה"]
def paragraph16 : List String := ["גביעים", "מעכבין", "זה", "את", "זה", "כפתורים", "מעכבין", "זה", "את", "זה", "פרחים", "מעכבין", "זה", "את", "זה", "גביעים", "כפתורים", "ופרחים", "מעכבין", "זה", "את", "זה"]
def paragraph17 : List String := ["בשלמא", "גביעים", "עשרים", "ושנים", "דכתיב", "(שמות", "כה,", "לד)", "ובמנורה", "ארבעה", "גביעים", "וגו'", "וכתיב", "(שמות", "כה,", "לג)", "שלשה", "גביעים", "משוקדים", "בקנה", "האחד", "כפתור", "ופרח", "וגו'", "ארבעה", "דידה"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev goblets (branches perBranch onShaft : Nat) : Nat := onShaft + branches * perBranch
abbrev complete (g k f : Nat) : Bool := g == 22 && k == 11 && f == 9

theorem textualCase  :
    ((words.drop 60).take 3 = ["ובמנורה", "ארבעה", "גביעים"]) ∧
    (goblets 6 3 4 = 22) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 45).take 7 = ["גביעים", "כפתורים", "ופרחים", "מעכבין", "זה", "את", "זה"]) ∧
    (complete 22 11 9 = true ∧ complete 21 11 9 = false ∧ complete 22 11 8 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GobletsKnobsAndFlowersOfTheCandelabrum
