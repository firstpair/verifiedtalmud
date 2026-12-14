import VerifiedTalmud.Catalog
/-! 68b:10–11. The first flag says the claim is the dowry support, the second that it is collected from movable property. Support is not like a stipulation of the marriage contract: it is collected from any property. A stipulation of the marriage contract is collected from land only, not from movables. -/
namespace Talmud.SupportCollectedFromMovables
open Catalog

def paragraph10 : List String := ["אמר", "רב", "הונא", "אמר", "רבי", "פרנסה", "אינה", "כתנאי", "כתובה", "מאי", "אינה", "כתנאי", "כתובה", "אי", "נימא", "דאילו", "פרנסה", "טרפא", "ממשעבדי", "ותנאי", "כתובה", "לא", "טרפא", "ממשעבדי", "מאי", "קמ\"ל", "הא", "מעשים", "בכל", "יום", "מוציאין", "לפרנסה", "ואין", "מוציאין", "למזונות"]
def paragraph11 : List String := ["ואלא", "דאילו", "פרנסה", "גביא", "נמי", "ממטלטלי", "ותנאי", "כתובה", "ממקרקעי", "גביא", "ממטלטלי", "לא", "גביא"]

def words : List String := paragraph10 ++ paragraph11
abbrev collects (isSupport fromMovables : Bool) : Bool := isSupport || !fromMovables

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 0).take 3 = ["אמר", "רב", "הונא"]) else
  if p = «rabi» then decide ((words.drop 3).take 3 = ["אמר", "רבי", "פרנסה"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 5).take 4 = ["פרנסה", "אינה", "כתנאי", "כתובה"]) ∧
    (collects true m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (x : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 41).take 7 = ["ותנאי", "כתובה", "ממקרקעי", "גביא", "ממטלטלי", "לא", "גביא"]) ∧
    (collects false true = false ∧ collects false false = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.SupportCollectedFromMovables
