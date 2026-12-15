import VerifiedTalmud.Catalog
/-! 99a:14–15. The flags mark a buyer and a bailee. Pulling, instituted for buyers, was instituted for bailees as well. The flags mark that the bailee pulled the item and that he agreed to guard it. Once he pulls it, the bailee is bound. Rabbi Elazar is the Amora Rabbi Elazar ben Pedat. -/
namespace Talmud.PullingForBuyersAndBailees
open Catalog

def paragraph14 : List String := ["ופליגא", "דר'", "אלעזר", "דא\"ר", "אלעזר", "כדרך", "שתקנו", "משיכה", "בלקוחות", "כך", "תקנו", "משיכה", "בשומרים"]
def paragraph15 : List String := ["תניא", "נמי", "הכי", "כשם", "שתקנו", "משיכה", "בלקוחות", "כך", "תקנו", "משיכה", "בשומרים", "וכשם"]

def words : List String := paragraph14 ++ paragraph15
abbrev acquiresByPulling (buyer bailee : Bool) : Bool := buyer || bailee
abbrev baileeBound (pulled agreed : Bool) : Bool := pulled && agreed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 2).take 1 = ["אלעזר"]) else
  false

theorem textualCase (b k : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 5).take 4 = ["כדרך", "שתקנו", "משיכה", "בלקוחות"]) ∧
    (acquiresByPulling b k = true ↔ b = true ∨ k = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases k <;> decide

theorem consequence (p a : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 20).take 5 = ["כך", "תקנו", "משיכה", "בשומרים", "וכשם"]) ∧
    (baileeBound p a = true ↔ p = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases a <;> decide

end Talmud.PullingForBuyersAndBailees
