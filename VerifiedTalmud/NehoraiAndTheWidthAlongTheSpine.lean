import VerifiedTalmud.Catalog
/-! 55b:15–16. In an illustrative strip with two equal-length sections, require width w in each, or just average width w. If the first section falls short and the total suffices, the second must exceed the target. When the combined widths are exactly twice the target, full coverage forces both equal sections to have precisely that width. This is a geometric illustration of the distinction. -/
namespace Talmud.NehoraiAndTheWidthAlongTheSpine
open Catalog

def paragraph15 : List String := ["אמר", "מר", "אם", "נשתייר", "בו", "כסלע", "כשרה", "היכא", "אמר", "רב", "יהודה", "אמר", "שמואל", "על", "פני", "השדרה", "כולה"]
def paragraph16 : List String := ["איבעיא", "להו", "דאריך", "וקטין", "דכי", "מצרף", "לה", "הוי", "כסלע", "או", "דלמא", "ברוחב", "סלע", "על", "פני", "השדרה", "כולה", "תא", "שמע", "דפריש", "רבי", "נהוראי", "משמיה", "דשמואל", "ברוחב", "כסלע", "על", "פני", "כל", "השדרה", "כולה"]

def words : List String := paragraph15 ++ paragraph16
abbrev total (a b w : Nat) := 2*w ≤ a+b
abbrev throughout (a b w : Nat) := w ≤ a ∧ w ≤ b

def inPassage (p : Person) : Bool :=
  if p = «rabbi-nehorai» then decide ((words.drop 38).take 1 = ["נהוראי"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 12).take 1 = ["שמואל"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 9).take 2 = ["רב", "יהודה"]) else
  false

theorem textualCase (a b w : Nat) :
    (inPassage «rabbi-nehorai» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 19).take 7 = ["דאריך", "וקטין", "דכי", "מצרף", "לה", "הוי", "כסלע"] ∧
     (words.drop 41).take 7 = ["ברוחב", "כסלע", "על", "פני", "כל", "השדרה", "כולה"]) ∧
    (total a b w → a < w → w < b ∧ ¬ throughout a b w) := by
  refine ⟨by decide, ?_⟩
  unfold total throughout
  omega

theorem consequence (a b w : Nat) :
    (inPassage «rabbi-nehorai» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 13).take 4 = ["על", "פני", "השדרה", "כולה"] ∧
     (words.drop 36).take 5 = ["דפריש", "רבי", "נהוראי", "משמיה", "דשמואל"]) ∧
    (a+b = 2*w → (throughout a b w ↔ a = w ∧ b = w)) := by
  refine ⟨by decide, ?_⟩
  unfold throughout
  omega

end Talmud.NehoraiAndTheWidthAlongTheSpine
