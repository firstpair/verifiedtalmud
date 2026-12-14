import VerifiedTalmud.Catalog
/-! 75b:12. Measure the remaining strip and the whole circumference in one unit. Majority means more than half. The missing part is the whole less the covered part. The answer given to Ravina requires only a majority. -/
namespace Talmud.ThreadOverMostOfCrown
open Catalog

def words : List String := ["ואם", "נשתייר", "מעטרה", "כו':", "יתיב", "רבינא", "וקמיבעיא", "ליה", "מלא", "החוט", "שאמרו", "על", "פני", "כולה", "או", "על", "פני", "רובה", "אמר", "ליה", "רבא", "תוספאה", "לרבינא", "מלא", "החוט", "על", "פני", "רובה", "וכלפי", "רישא"]

def enough (covered whole : Nat) := whole < 2*covered

def inPassage (p : Person) : Bool :=
  if p = «rabbah-tosafaah» then decide ((words.drop 21).take 1 = ["תוספאה"]) else
  false

theorem textualCase (w : Nat) :
    (inPassage «rabbah-tosafaah» = true ∧
     (words.drop 11).take 7 = ["על", "פני", "כולה", "או", "על", "פני", "רובה"]) ∧
    (enough w w ↔ 0 < w) := by
  refine ⟨by decide, ?_⟩
  unfold enough
  omega

theorem consequence (c w : Nat) :
    (inPassage «rabbah-tosafaah» = true ∧
     (words.drop 23).take 7 = ["מלא", "החוט", "על", "פני", "רובה", "וכלפי", "רישא"]) ∧
    (enough c w → c ≤ w → w - c < c) := by
  refine ⟨by decide, ?_⟩
  unfold enough
  omega

end Talmud.ThreadOverMostOfCrown
