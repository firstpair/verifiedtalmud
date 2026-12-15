import VerifiedTalmud.Catalog
/-! 35a:14–16. The number counts cubits beyond the limit. It is void only if it rolled beyond four cubits; one who places his eruv has four cubits around it. The flags mark that retrieving the eruv involves only a rabbinic prohibition, and Rabbi’s view that such prohibitions were not imposed at twilight. On that view the eruv would hold. -/
namespace Talmud.EruvRolledOutsideTheLimit
open Catalog

def paragraph14 : List String := ["גמ׳", "נתגלגל", "חוץ", "לתחום", "אמר", "רבא", "לא", "שנו", "אלא", "שנתגלגל", "חוץ", "לארבע", "אמות", "אבל", "לתוך", "ד'", "אמות", "הנותן", "עירובו", "יש", "לו", "ד'", "אמות:"]
def paragraph15 : List String := ["נפל", "עליו", "גל", "וכו':", "קא", "ס\"ד", "דאי", "בעי", "מצי", "שקיל", "ליה"]
def paragraph16 : List String := ["לימא", "מתניתין", "דלא", "כרבי", "דאי", "כרבי", "האמר", "כל", "דבר", "שהוא", "משום", "שבות", "לא", "גזרו", "עליו", "בין", "השמשות"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev validEruv (cubitsOutside : Nat) : Prop := cubitsOutside ≤ 4
abbrev eruvHolds (onlyShevut rabbiView : Bool) : Bool := onlyShevut && rabbiView

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 4).take 2 = ["אמר", "רבא"]) else
  if p = «rabi» then decide ((words.drop 37).take 1 = ["כרבי"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 6).take 7 = ["לא", "שנו", "אלא", "שנתגלגל", "חוץ", "לארבע", "אמות"]) ∧
    (validEruv 3 ∧ ¬ validEruv (d + 5)) := by
  refine ⟨by decide, ?_⟩
  unfold validEruv
  omega

theorem consequence (s : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 38).take 13 = ["דאי", "כרבי", "האמר", "כל", "דבר", "שהוא", "משום", "שבות", "לא", "גזרו", "עליו", "בין", "השמשות"]) ∧
    (eruvHolds true true = true ∧ eruvHolds s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.EruvRolledOutsideTheLimit
