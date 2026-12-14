import VerifiedTalmud.Catalog
/-! 45b:11–12. Prices are counted in half-dinars. A terapa’ik, which Rav Sheshet identifies as an istera, is half a dinar, so the buyer may pay at most one half-dinar more than the value. The first flag says the offer matches their value, the second that it disparages them, like a date for each pair. Abaye regrets the disparaging offer: a proper offer is at their value and not disparaging. -/
namespace Talmud.TerapaikAndTheSackOfPhylacteries
open Catalog

def paragraph11 : List String := ["תנו", "רבנן", "מעלין", "בדמיהן", "עד", "כדי", "טרפעיק", "מאי", "טרפעיק", "אמר", "רב", "ששת", "איסתירא"]
def paragraph12 : List String := ["ההיא", "טייעתא", "דאייתי", "חייתא", "דתפילי", "לקמיה", "דאביי", "אמר", "לה", "יהבת", "לי", "ריש", "ריש", "בתמרי", "אימליא", "זיהרא", "שקלא", "שדתינהו", "בנהרא", "אמר", "לא", "אבעי", "לי", "לזלזולינהו", "באפה", "כולי", "האי:"]

def words : List String := paragraph11 ++ paragraph12
abbrev cap (value : Nat) : Nat := value + 1
abbrev properOffer (atValue disparaging : Bool) : Bool := atValue && !disparaging

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 9).take 4 = ["אמר", "רב", "ששת", "איסתירא"]) else
  if p = «abaye» then decide ((words.drop 18).take 2 = ["לקמיה", "דאביי"]) else
  false

theorem textualCase (v : Nat) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 2).take 5 = ["מעלין", "בדמיהן", "עד", "כדי", "טרפעיק"]) ∧
    (cap v - v = 1 ∧ v + 2 > cap v) := by
  refine ⟨by decide, ?_⟩
  unfold cap
  omega

theorem consequence (a d : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 33).take 6 = ["לא", "אבעי", "לי", "לזלזולינהו", "באפה", "כולי"]) ∧
    (properOffer a d = true ↔ a = true ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases d <;> decide

end Talmud.TerapaikAndTheSackOfPhylacteries
