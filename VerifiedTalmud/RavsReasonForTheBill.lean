import VerifiedTalmud.Catalog
/-! 73a:1. No man makes his intercourse promiscuous, so a bill is needed, but the condition was not waived and no marriage contract is paid. The pair is (marriage contract, bill). He would owe the marriage contract as well as the bill. -/
namespace Talmud.RavsReasonForTheBill
open Catalog

def words : List String := ["לא", "תימא", "טעמיה", "דרב", "כיון", "שכנסה", "סתם", "אחולי", "אחליה", "לתנאיה", "אלא", "טעמא", "דרב", "לפי", "שאין", "אדם", "עושה", "בעילתו", "בעילת", "זנות"]

abbrev outcome (waivedCondition avoidsPromiscuity : Bool) : Bool × Bool := (waivedCondition, waivedCondition || avoidsPromiscuity)

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 12).take 3 = ["דרב", "לפי", "שאין"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 13).take 7 = ["לפי", "שאין", "אדם", "עושה", "בעילתו", "בעילת", "זנות"]) ∧
    (outcome false a = (false, a)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 4).take 6 = ["כיון", "שכנסה", "סתם", "אחולי", "אחליה", "לתנאיה"]) ∧
    (outcome true a = (true, true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.RavsReasonForTheBill
