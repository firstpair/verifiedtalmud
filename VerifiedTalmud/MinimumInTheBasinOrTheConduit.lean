import VerifiedTalmud.Catalog
import VerifiedTalmud.DrilledBasinConduit
/-! 21b:13. The objection continues at 22a:1. Rav Adda bar Aha’s conduit reading preserves Rabbi Yosei son of Rabbi Hanina’s requirement for the supplying basin at 21b:12. Capacity counts complete washings. Assume exactly four washings available in the basin. Compare the proposed outlet minimum with Rav Adda bar Aha’s explanation of how the baraita fits Rabbi Yosei son of Rabbi Hanina. -/
namespace Talmud.MinimumInTheBasinOrTheConduit
open Catalog

def words : List String := ["מיתיבי", "כל", "הכלי'", "מקדשין", "בין", "שיש", "בהן", "רביעי'"]

def context21bp12 : List String := ["גופא", "אמר", "רבי", "יוסי", "ברבי", "חנינא", "כל", "כיור", "שאין", "בו", "כדי", "לקדש", "ארבעה", "כהנים", "ממנו", "אין", "מקדשין", "בו", "שנאמר", "(שמות", "מ,", "לא)", "ורחצו", "ממנו", "משה", "ואהרן", "ובניו", "וגו'"]
def context22ap2 : List String := ["אמר", "רב", "אדא", "בר", "אחא", "בקודח", "בתוכו"]
abbrev usable1769 (service : Bool) (washings : Nat) := Talmud.DrilledBasinConduit.validWashing service (decide (4 ≤ washings))
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((context21bp12.drop 2).take 4 = ["רבי", "יוסי", "ברבי", "חנינא"]) else
  if p = «rav-adda-b-aha» then decide ((context22ap2.drop 1).take 4 = ["רב", "אדא", "בר", "אחא"]) else
  false

theorem textualCase (s : Bool) (n : Nat) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rav-adda-b-aha» = true ∧
     (words.drop 0).take 1 = ["מיתיבי"] ∧
     (words.drop 1).take 3 = ["כל", "הכלי'", "מקדשין"]) ∧
    (usable1769 s n = true ↔ s = true ∧ 4 ≤ n) := by
  refine ⟨by decide, ?_⟩
  simp [usable1769, Talmud.DrilledBasinConduit.validWashing]

theorem consequence (s q : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rav-adda-b-aha» = true ∧
     (words.drop 4).take 4 = ["בין", "שיש", "בהן", "רביעי'"]) ∧
    (usable1769 s 4 ≠ (usable1769 s 4 && q) ↔ s = true ∧ q = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases q <;> decide

end Talmud.MinimumInTheBasinOrTheConduit
