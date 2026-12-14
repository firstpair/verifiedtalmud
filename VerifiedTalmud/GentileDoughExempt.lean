import VerifiedTalmud.Catalog
/-! 67a:6–7. It is written twice: one gives the minimum measure, the other excludes the dough of gentiles and of the Temple. The first flag marks dough of a gentile, the second the verbal analogy of Rabbi Meir and Rabbi Yehuda. Rabbi Yosei and Rabbi Shimon exempt it; with the analogy it is obligated. -/
namespace Talmud.GentileDoughExempt
open Catalog

def paragraph6 : List String := ["אבל", "הכא", "תרי", "זימני", "עריסותיכם", "כתיב", "חד", "עריסותיכם", "כדי", "עיסתכם", "וחד", "עריסותיכם", "ולא", "עיסת", "עובדי", "כוכבים", "ולא", "עיסת", "הקדש"]
def paragraph7 : List String := ["או", "דלמא", "רבי", "יוסי", "ורבי", "שמעון", "קתני", "לה", "דקא", "פטרי", "אבל", "רבי", "מאיר", "ורבי", "יהודה", "גמרי", "ראשית", "ראשית", "מהתם"]

def words : List String := paragraph6 ++ paragraph7
abbrev exclusions (mentions sizeUses : Nat) : Nat := mentions - sizeUses
abbrev exempt (gentileOwned analogyView : Bool) : Bool := gentileOwned && !analogyView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 21).take 3 = ["רבי", "יוסי", "ורבי"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 23).take 3 = ["ורבי", "שמעון", "קתני"]) else
  if p = «rabbi-meir» then decide ((words.drop 30).take 3 = ["רבי", "מאיר", "ורבי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 33).take 2 = ["יהודה", "גמרי"]) else
  false

theorem textualCase (m : Nat) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 2).take 4 = ["תרי", "זימני", "עריסותיכם", "כתיב"]) ∧
    (m = 2 → exclusions m 1 = 1) := by
  refine ⟨by decide, ?_⟩
  unfold exclusions
  omega

theorem consequence (a : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 30).take 8 = ["רבי", "מאיר", "ורבי", "יהודה", "גמרי", "ראשית", "ראשית", "מהתם"]) ∧
    (exempt true a = !a ∧ exempt false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.GentileDoughExempt
