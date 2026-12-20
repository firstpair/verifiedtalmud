import VerifiedTalmud.Catalog
/-! 108a:7, 108a:8. Assume one sworn denial followed by confession and a second followed by witnesses. Compare excluding the fifth by payer and by property, holding the ox fixed. Under the two proposals, disagreement requires a double charge and a mismatch between common payer and common property. The case of one ox and two guardians has that mismatch. The question remains open. -/
namespace Talmud.OneOxWithTwoGuardians
open Catalog

def paragraph7 : List String := ["בעי", "רבינא", "חומש", "וכפילא", "בתרי", "גברי", "מאי", "היכי", "דמי", "כגון", "שמסר", "שורו", "לשני", "בני", "אדם", "וטענו", "בו", "טענת", "גנב", "חד", "נשבע", "והודה", "וחד", "נשבע", "ובאו", "עדים", "מאי"]
def paragraph8 : List String := ["מי", "אמרינן", "בחד", "גברא", "קפיד", "רחמנא", "דלא", "משלם", "חומשא", "וכפילא", "האי", "נשלם", "כפילא", "והאי", "נשלם", "חומשא", "או", "דלמא", "עלויה", "חד", "ממונא", "קפיד", "רחמנא", "דלא", "נשלם", "עלה", "חומשא", "וכפילא", "והכא", "נמי", "חד", "ממונא", "הוא", "תיקו:"]
def context108ap6 : List String := ["אלא", "לאו", "שמע", "מינה", "ממון", "המחייבו", "כפל", "פוטרתו", "מן", "החומש", "ש\"מ"]
def words : List String := paragraph7 ++ paragraph8

def fifth (byObject commonKeeper commonObject doubleDue : Bool) :=
  !(doubleDue && (if byObject then commonObject else commonKeeper))

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 0).take 2 = ["בעי", "רבינא"]) else
  false

theorem pair (same : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (context108ap6.drop 4).take 6 = ["ממון", "המחייבו", "כפל", "פוטרתו", "מן", "החומש"] ∧
     (words.drop 10).take 5 = ["שמסר", "שורו", "לשני", "בני", "אדם"] ∧
     (words.drop 19).take 7 = ["חד", "נשבע", "והודה", "וחד", "נשבע", "ובאו", "עדים"]) ∧
    ((fifth false same true true ≠ fifth true same true true ↔ same = false) ∧ fifth false true true true = false) := by
  refine ⟨by decide, ?_⟩
  cases same <;> decide

theorem unresolved (same ox doubleDue : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 29).take 4 = ["בחד", "גברא", "קפיד", "רחמנא"] ∧
     (words.drop 43).take 7 = ["או", "דלמא", "עלויה", "חד", "ממונא", "קפיד", "רחמנא"] ∧
     (words.drop 57).take 4 = ["חד", "ממונא", "הוא", "תיקו:"]) ∧
    (fifth false same ox doubleDue ≠ fifth true same ox doubleDue ↔ doubleDue = true ∧ same ≠ ox) := by
  refine ⟨by decide, ?_⟩
  cases same <;> cases ox <;> cases doubleDue <;> decide

end Talmud.OneOxWithTwoGuardians
