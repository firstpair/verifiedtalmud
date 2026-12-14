import VerifiedTalmud.Catalog
/-! 57b:9. The flags mark a request to marry and that she reached majority. Majority counts as a request. The flag marks that she was betrothed before majority; months are counted as thirty days. She is given thirty days, others twelve months. -/
namespace Talmud.TwelveMonthsFromTheRequest
open Catalog

def words : List String := ["תא", "שמע", "המארס", "את", "הבתולה", "בין", "שתבעה", "הבעל", "והיא", "מעכבת", "ובין", "שתבעה", "היא", "ובעל", "מעכב", "נותנין", "לה", "שנים", "עשר", "חדש", "משעת", "תביעה", "אבל", "לא", "משעת", "אירוסין", "ובגרה", "הרי", "היא", "כתבועה", "כיצד", "בגרה", "יום", "אחד", "ונתקדשה", "נותנין", "לה", "שנים", "עשר", "חדש", "ולארוסה", "שלשים", "יום", "תיובתא", "דרב", "הונא", "תיובתא"]

abbrev twelveMonths (askedToMarry matured : Bool) : Bool := askedToMarry || matured
abbrev prepDays (betrothedBeforeMajority : Bool) : Nat := if betrothedBeforeMajority then 30 else 12 * 30

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 43).take 3 = ["תיובתא", "דרב", "הונא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 26).take 4 = ["ובגרה", "הרי", "היא", "כתבועה"]) ∧
    (twelveMonths false true = true ∧ twelveMonths false false = false ∧ twelveMonths true m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    (inPassage «rav-huna» = true ∧
     (words.drop 40).take 3 = ["ולארוסה", "שלשים", "יום"]) ∧
    (prepDays true = 30 ∧ prepDays false = 360) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwelveMonthsFromTheRequest
