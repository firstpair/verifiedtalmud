import VerifiedTalmud.Catalog
/-! 8a:1–2. The first flag marks moving them from place to place, the second that they grow weary. The court moves witnesses so that they become confused and retract. The flags mark a sota and a leper. For both the verse says “and the priest shall set” before the Lord, so either one stands there. -/
namespace Talmud.SotaAndLeperStandBeforeTheLord
open Catalog

def paragraph1 : List String := ["התם", "קיימא", "דמסקינן", "לה", "ומחתינן", "לה", "כדי", "לייגעה", "דתניא", "רבי", "שמעון", "בן", "אלעזר", "אומר", "בית", "דין", "מסיעין", "את", "העדים", "ממקום", "למקום", "כדי", "שתטרף", "דעתן", "עליהן", "ויחזרו", "בהן"]
def paragraph2 : List String := ["ששם", "משקין", "את", "הסוטות", "וכו'", "בשלמא", "סוטות", "דכתיב", "(במדבר", "ה,", "יח)", "והעמיד", "הכהן", "את", "האשה", "לפני", "ה'", "מצורעין", "נמי", "דכתיב", "(ויקרא", "יד,", "יא)", "והעמיד", "הכהן", "המטהר", "וגו'", "אלא", "יולדת", "מאי", "טעמא"]

def words : List String := paragraph1 ++ paragraph2
abbrev retract (moved wearied : Bool) : Bool := moved && wearied
abbrev atGate (sota leper : Bool) : Bool := sota || leper

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 9).take 4 = ["רבי", "שמעון", "בן", "אלעזר"]) else
  false

theorem textualCase (m w : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 14).take 13 = ["בית", "דין", "מסיעין", "את", "העדים", "ממקום", "למקום", "כדי", "שתטרף", "דעתן", "עליהן", "ויחזרו", "בהן"]) ∧
    (retract m w = true ↔ m = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases w <;> decide

theorem consequence (s l : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 32).take 3 = ["בשלמא", "סוטות", "דכתיב"]) ∧
    (atGate s l = true ↔ s = true ∨ l = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases l <;> decide

end Talmud.SotaAndLeperStandBeforeTheLord
