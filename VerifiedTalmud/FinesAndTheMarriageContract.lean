import VerifiedTalmud.Catalog
/-! 11a:13–14. First flag: the fine is waived; second: the man sinned. A fine exists so that the sinner will not profit; that reason does not carry over to the marriage contract. First flag: she has a marriage contract; second: the husband wishes to divorce her. The contract exists so that divorcing her will not be easy for him; that reason does not carry over to fines. -/
namespace Talmud.FinesAndTheMarriageContract
open Catalog

def paragraph13 : List String := ["אביי", "לא", "אמר", "כרבא", "התם", "קנסא", "היינו", "טעמא", "שלא", "יהא", "חוטא", "נשכר"]
def paragraph14 : List String := ["רבא", "לא", "אמר", "כאביי", "כתובה", "היינו", "טעמא", "שלא", "תהא", "קלה", "בעיניו", "להוציאה:"]

def words : List String := paragraph13 ++ paragraph14
abbrev sinnerGains (fineWaived sinned : Bool) : Bool := fineWaived && sinned
abbrev easyDivorce (hasKetubah wantsOut : Bool) : Bool := wantsOut && !hasKetubah

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 12).take 1 = ["רבא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 4).take 8 = ["התם", "קנסא", "היינו", "טעמא", "שלא", "יהא", "חוטא", "נשכר"]) ∧
    (sinnerGains true true = true ∧ sinnerGains false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (w : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 16).take 7 = ["כתובה", "היינו", "טעמא", "שלא", "תהא", "קלה", "בעיניו"]) ∧
    (easyDivorce false true = true ∧ easyDivorce true w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.FinesAndTheMarriageContract
