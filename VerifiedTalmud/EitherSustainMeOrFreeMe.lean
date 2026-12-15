import VerifiedTalmud.Catalog
/-! 12a:20–21. The master told him to sustain himself from his earnings, and in years of famine they did not suffice; Rabban Shimon ben Gamliel lets him demand, the Rabbis do not. The flags select his view and mark famine. Rabban Shimon ben Gamliel; anyone the model marks as holding it is he. -/
namespace Talmud.EitherSustainMeOrFreeMe
open Catalog

def paragraph20 : List String := ["אלא", "הכא", "במאי", "עסקינן", "דאמר", "לו", "צא", "מעשה", "ידיך", "למזונותיך", "ובשני", "בצורת", "לא", "ספק"]
def paragraph21 : List String := ["רשב\"ג", "סבר", "או", "פרנסני", "או", "הוציאני", "לחירות", "כי", "היכי", "דחזו", "לי", "אינשי", "ומרחמין", "עלי", "ורבנן", "סברי", "מאן", "דמרחם", "אבני", "חרי", "אעבד", "נמי", "רחומי", "מרחם"]

def words : List String := paragraph20 ++ paragraph21
abbrev mayDemand (rsgView famine : Bool) : Bool := rsgView && famine
abbrev holds (p : Person) : Bool := decide (p = «rabban-shimon-b-gamliel-(ii)»)

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 14).take 2 = ["רשב\"ג", "סבר"]) else
  false

theorem textualCase (r f : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 10).take 4 = ["ובשני", "בצורת", "לא", "ספק"]) ∧
    (mayDemand true true = true ∧ mayDemand false f = false ∧ mayDemand r false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases f <;> decide

theorem consequence  :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 14).take 7 = ["רשב\"ג", "סבר", "או", "פרנסני", "או", "הוציאני", "לחירות"]) ∧
    (∀ p : Person, holds p = true → p = «rabban-shimon-b-gamliel-(ii)») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.EitherSustainMeOrFreeMe
