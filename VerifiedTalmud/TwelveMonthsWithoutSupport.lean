import VerifiedTalmud.Catalog
/-! 64a:1–2. The objection is that the case of Rav Zevid’s daughter-in-law was decided although Rava had not resolved the question. Rav Kahana, who reports this, has several namesakes and is not linked. Twelve months of waiting with no maintenance from the husband. -/
namespace Talmud.TwelveMonthsWithoutSupport
open Catalog

def paragraph1 : List String := ["משום", "דרב", "זביד", "גברא", "רבה", "הוא", "אפכיתו", "ליה", "לדינא", "עילויה", "האמר", "רב", "כהנא", "מיבעיא", "בעי", "לה", "רבא", "ולא", "פשיט", "השתא", "דלא", "אתמר", "לא", "הכי", "ולא", "הכי", "תפסה", "לא", "מפקינן", "מינה", "לא", "תפסה", "לא", "יהבינן", "לה"]
def paragraph2 : List String := ["ומשהינן", "לה", "תריסר", "ירחי", "שתא", "אגיטא", "ובהנך", "תריסר", "ירחי", "שתא", "לית", "לה", "מזוני", "מבעל"]

def words : List String := paragraph1 ++ paragraph2
abbrev wronged : Person := «rav-zevid»
abbrev dilemmaOf : Person := «rava»

def inPassage (p : Person) : Bool :=
  if p = «rav-zevid» then decide ((words.drop 1).take 2 = ["דרב", "זביד"]) else
  if p = «rava» then decide ((words.drop 14).take 3 = ["בעי", "לה", "רבא"]) else
  false

theorem textualCase  :
    (inPassage «rav-zevid» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 10 = ["משום", "דרב", "זביד", "גברא", "רבה", "הוא", "אפכיתו", "ליה", "לדינא", "עילויה"] ∧
     (words.drop 13).take 6 = ["מיבעיא", "בעי", "לה", "רבא", "ולא", "פשיט"]) ∧
    (wronged = «rav-zevid» ∧ dilemmaOf = «rava») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (wait fed : Nat) :
    (inPassage «rav-zevid» = true ∧
     inPassage «rava» = true ∧
     (words.drop 37).take 3 = ["תריסר", "ירחי", "שתא"]) ∧
    (wait = 12 → fed = 0 → wait - fed = 12 ∧ fed < wait) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TwelveMonthsWithoutSupport
