import VerifiedTalmud.Catalog
/-! 29b:1–2. The first flag marks Rabbi Yoḥanan’s view, the second reversing the stated order. Rabbi Yoḥanan invalidates it; Reish Lakish validates. The first flag marks the agent who saw the writing, the second an agent appointed by the court. The court’s agent need not say it. -/
namespace Talmud.ItemTakenAfterTheBill
open Catalog

def paragraph1 : List String := ["שקול", "מינה", "חפץ", "והדר", "הב", "לה", "גיטא", "ואזל", "איהו", "ויהיב", "לה", "גיטא", "והדר", "שקל", "מינה", "חפץ", "רבי", "יוחנן", "פוסל", "בו", "וכ\"ש", "בשלוחו", "וריש", "לקיש", "מכשיר", "בשלוחו", "וכ\"ש", "בו:"]
def paragraph2 : List String := ["מתני׳", "המביא", "גט", "ממדינת", "הים", "וחלה", "עושה", "שליח", "בב\"ד", "ומשלחו", "ואומר", "לפניהם", "בפני", "נכתב", "ובפני", "נחתם", "ואין", "שליח", "אחרון", "צריך", "שיאמר", "בפני", "נכתב", "ובפני", "נחתם", "אלא", "אומר", "שליח", "ב\"ד", "אני:"]

def words : List String := paragraph1 ++ paragraph2
abbrev validBill (yohananView reversedOrder : Bool) : Bool := !(yohananView && reversedOrder)
abbrev mustDeclare (firstAgent courtAgent : Bool) : Bool := firstAgent && !courtAgent

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 17).take 1 = ["יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 22).take 2 = ["וריש", "לקיש"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 16).take 4 = ["רבי", "יוחנן", "פוסל", "בו"]) ∧
    (validBill true true = false ∧ validBill false r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 44).take 9 = ["ואין", "שליח", "אחרון", "צריך", "שיאמר", "בפני", "נכתב", "ובפני", "נחתם"]) ∧
    (mustDeclare f true = false ∧ mustDeclare true false = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.ItemTakenAfterTheBill
