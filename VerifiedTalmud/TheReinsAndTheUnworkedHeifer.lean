import VerifiedTalmud.Catalog
/-! 52a:7. The objection assumes every qualifying burden disqualifies the heifer. Given the baraita’s finding of fitness, that assumption excludes treating these reins as a burden. The cited disqualification is one-way. Unfitness alone would be compatible with either classification of the reins. -/
namespace Talmud.TheReinsAndTheUnworkedHeifer
open Catalog

def words : List String := ["מיתיבי", "קשרה", "בעליה", "במוסרה", "כשרה", "ואי", "ס\"ד", "משאוי", "הוא", "(במדבר", "יט,", "ב)", "אשר", "לא", "עלה", "עליה", "עול", "אמר", "רחמנא"]

abbrev consistent243 (burden fit : Bool) := burden = true → fit = false

theorem textualCase (b : Bool) :
    ((words.drop 1).take 4 = ["קשרה", "בעליה", "במוסרה", "כשרה"] ∧
     (words.drop 12).take 5 = ["אשר", "לא", "עלה", "עליה", "עול"]) ∧
    (consistent243 b true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    ((words.drop 5).take 4 = ["ואי", "ס\"ד", "משאוי", "הוא"]) ∧
    (consistent243 b false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.TheReinsAndTheUnworkedHeifer
