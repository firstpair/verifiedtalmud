import VerifiedTalmud.Catalog
/-! 19b:8–9. The flags say a person enters himself into doubt and that the heap can still be measured. Rabbi Shimon, taken as Rabbi Shimon bar Yoḥai of the mishna, holds that a person does enter into doubt, so the vow binds even when the heap is lost. The flag says the people are familiar with the Temple chamber’s teruma. Where they are familiar, as in Judea, the vow is forbidden: a doubt is resolved stringently. -/
namespace Talmud.EnteringIntoDoubtAndUnspecifiedTeruma
open Catalog

def paragraph8 : List String := ["אי", "הכי", "מאי", "איריא", "שנגנב", "או", "שאבד", "אלא", "להודיעך", "כוחו", "דרבי", "שמעון", "דאף", "על", "גב", "דנגנב", "או", "שאבד", "קסבר", "מעייל", "איניש", "נפשיה", "לספיקא"]
def paragraph9 : List String := ["רבי", "יהודה", "אומר", "סתם", "תרומה", "ביהודה", "כו'", "הא", "מכירין", "אסורין", "אלמא", "ספיקא", "לחומרא"]

def words : List String := paragraph8 ++ paragraph9
abbrev bound (entersDoubt measurable : Bool) : Bool := measurable || entersDoubt
abbrev entersDoubtBy (p : Person) : Bool := decide (p = «shimon-bar-yochai»)
abbrev rulesStrict (p : Person) (familiar : Bool) : Bool := decide (p = «rabbi-yehudah-b-ilai») && familiar

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 10).take 2 = ["דרבי", "שמעון"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 23).take 3 = ["רבי", "יהודה", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 19).take 4 = ["מעייל", "איניש", "נפשיה", "לספיקא"]) ∧
    (bound (entersDoubtBy «shimon-bar-yochai») false = true ∧ bound false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 23).take 6 = ["רבי", "יהודה", "אומר", "סתם", "תרומה", "ביהודה"]) ∧
    (rulesStrict «rabbi-yehudah-b-ilai» true = true ∧ rulesStrict «rabbi-yehudah-b-ilai» false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EnteringIntoDoubtAndUnspecifiedTeruma
