import VerifiedTalmud.Catalog
/-! 8b:16. The flags mark an offense punished by karet when intentional and by a sin offering when unwitting. Rabbi (Yehuda HaNasi) needs “with her” for this baraita. The flags mark that the anointed priest erred and that the offense carries karet. He too brings the bull only for such an offense. -/
namespace Talmud.RabbiOnTheCourtsBull
open Catalog

def words : List String := ["ורבי", "האי", "עליה", "מאי", "עביד", "ליה", "מיבעי", "ליה", "לכדתניא", "אין", "חייבין", "ב\"ד", "אלא", "על", "דבר", "שזדונו", "כרת", "ושגגתו", "חטאת", "וכן", "המשיח"]

abbrev courtBull (karetIfIntentional sinOfferingIfUnwitting : Bool) : Bool := karetIfIntentional && sinOfferingIfUnwitting
abbrev bullOwed (bodyErred karetOffense : Bool) : Bool := bodyErred && karetOffense

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 0).take 1 = ["ורבי"]) else
  false

theorem textualCase (k s : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 12).take 7 = ["אלא", "על", "דבר", "שזדונו", "כרת", "ושגגתו", "חטאת"]) ∧
    (courtBull k s = true ↔ k = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases s <;> decide

theorem consequence (k : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 19).take 2 = ["וכן", "המשיח"]) ∧
    (bullOwed true k = true → k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.RabbiOnTheCourtsBull
