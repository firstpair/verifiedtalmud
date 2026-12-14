import VerifiedTalmud.Catalog
/-! 57b:10. Assume months of thirty days for the calculation. The text gives only the two periods. Use the same thirty-day months. -/
namespace Talmud.MatureBetrothalPeriod
open Catalog

def words : List String := ["מאי", "ולארוסה", "שלשים", "יום", "אמר", "רב", "פפא", "הכי", "קאמר", "בוגרת", "שעברו", "עליה", "שנים", "עשר", "חדש", "בבגרות", "ונתקדשה", "נותנין", "לה", "שלשים", "יום", "כאלמנה:"]

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 6).take 1 = ["פפא"]) else
  false

theorem textualCase (m d : Nat) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 10).take 6 = ["שעברו", "עליה", "שנים", "עשר", "חדש", "בבגרות"]) ∧
    (m = 12 → d = 30 → 30*m + d = 390) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (w v : Nat) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 17).take 5 = ["נותנין", "לה", "שלשים", "יום", "כאלמנה:"]) ∧
    (w = 30 → v = 12*30 → w < v) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.MatureBetrothalPeriod
