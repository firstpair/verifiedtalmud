import VerifiedTalmud.Catalog
/-! 6a:14–16. The number is the pilgrimage festivals that may pass before payment is late. Rava: charity is due immediately, since the poor are always present; offerings become late only after three festivals. The number is festivals passed. Rava: once one festival has passed he transgresses the positive mitzva, before the three that bring “do not delay”. -/
namespace Talmud.CharityDueAtOnce
open Catalog

def paragraph14 : List String := ["בפיך", "זו", "צדקה", "אמר", "רבא", "וצדקה", "מיחייב", "עלה", "לאלתר", "מ\"ט", "דהא", "קיימי", "עניים"]
def paragraph15 : List String := ["פשיטא", "מהו", "דתימא", "כיון", "דבעניינא", "דקרבנות", "כתיבא", "עד", "דעברי", "עלה", "ג'", "רגלים", "כקרבנות", "קמ\"ל", "התם", "הוא", "דתלינהו", "רחמנא", "ברגלים", "אבל", "הכא", "לא", "דהא", "שכיחי", "עניים"]
def paragraph16 : List String := ["אמר", "רבא", "כיון", "שעבר", "עליו", "רגל", "אחד", "עובר", "בעשה"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev deadline (isCharity : Bool) : Nat := if isCharity then 0 else 3
abbrev positiveViolated (festivals : Nat) : Bool := decide (1 ≤ festivals)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 4).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 5).take 4 = ["וצדקה", "מיחייב", "עלה", "לאלתר"]) ∧
    (deadline true = 0 ∧ deadline false = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 40).take 7 = ["כיון", "שעבר", "עליו", "רגל", "אחד", "עובר", "בעשה"]) ∧
    (positiveViolated 1 = true ∧ positiveViolated 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CharityDueAtOnce
