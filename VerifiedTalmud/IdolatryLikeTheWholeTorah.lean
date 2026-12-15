import VerifiedTalmud.Catalog
/-! 5a:13–14. The first flag marks an apostate from the whole Torah, the second an idolater. Offerings are accepted from Jewish sinners but not from these. An idolater counts as an apostate from the whole Torah, so his offering is never accepted; this refutes Rav Anan. -/
namespace Talmud.IdolatryLikeTheWholeTorah
open Catalog

def paragraph13 : List String := ["אימא", "סיפא", "חוץ", "מן", "המומר", "ומנסך", "את", "היין", "ומחלל", "שבת", "בפרהסיא", "האי", "מומר", "היכי", "דמי", "אי", "מומר", "לכל", "התורה", "כולה", "היינו", "רישא", "ואי", "מומר", "לדבר", "אחד", "קשיא", "מציעתא"]
def paragraph14 : List String := ["אלא", "לאו", "הכי", "קאמר", "חוץ", "מן", "המומר", "לנסך", "את", "היין", "ולחלל", "שבתות", "בפרהסיא", "אלמא", "מומר", "לעבודת", "כוכבים", "הוה", "מומר", "לכל", "התורה", "כולה", "ותיובתא", "דרב", "ענן", "תיובתא"]

def words : List String := paragraph13 ++ paragraph14
abbrev offeringAccepted (apostateWhole idolatry : Bool) : Bool := !apostateWhole && !idolatry

def inPassage (p : Person) : Bool :=
  if p = «rav-anan» then decide ((words.drop 51).take 2 = ["דרב", "ענן"]) else
  false

theorem textualCase  :
    (inPassage «rav-anan» = true ∧
     (words.drop 2).take 9 = ["חוץ", "מן", "המומר", "ומנסך", "את", "היין", "ומחלל", "שבת", "בפרהסיא"]) ∧
    (offeringAccepted false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Bool) :
    (inPassage «rav-anan» = true ∧
     (words.drop 41).take 9 = ["אלמא", "מומר", "לעבודת", "כוכבים", "הוה", "מומר", "לכל", "התורה", "כולה"]) ∧
    (offeringAccepted w true = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.IdolatryLikeTheWholeTorah
