import VerifiedTalmud.Catalog
/-! 108a:1–2. For the same property, witnesses establish the first sworn claim of theft and the keeper admits the later sworn claim of loss was false. Assume the first incurs double and the second would otherwise incur the additional fifth. On the item test, double for that item blocks the fifth. On the oath test the two must arise on the very same oath. Compare the predicates without resolving the dilemma. -/
namespace Talmud.DoubleOnOneOathAndFifthOnAnother
open Catalog

def paragraph1 : List String := ["ובאו", "עדים", "אקמייתא", "והודה", "אבתרייתא", "מאי"]
def paragraph2 : List String := ["ממון", "המחייבתו", "כפל", "פוטרו", "מן", "החומש", "והא", "איחייב", "ליה", "עילויה", "כפילא", "או", "דלמא", "שבועה", "המחייבתו", "כפל", "פוטרתו", "מן", "החומש", "והא", "שבועה", "בתרייתא", "הואיל", "דלא", "קא", "מחייבא", "ליה", "כפילא", "תחייביה", "חומשא"]

def words : List String := paragraph1 ++ paragraph2
def context107bp12 : List String := ["בעי", "רמי", "בר", "חמא", "ממון", "המחייבו", "כפל", "פוטרו", "מן", "החומש", "או", "דלמא", "שבועה", "המחייבתו", "כפל", "פוטרתו", "מן", "החומש"]
def context107bp13 : List String := ["היכי", "דמי", "כגון", "שטען", "טענת", "גנב", "ונשבע", "וחזר", "וטען", "טענת", "אבד", "ונשבע"]
def fifth (propertyBased sameItem sameOath : Bool) :=
  !(if propertyBased then sameItem else sameOath)
def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((context107bp12.drop 1).take 3 = ["רמי", "בר", "חמא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 0).take 6 = ["ובאו", "עדים", "אקמייתא", "והודה", "אבתרייתא", "מאי"]) ∧
    (((context107bp13.drop 3).take 9 = ["שטען", "טענת", "גנב", "ונשבע", "וחזר", "וטען", "טענת", "אבד", "ונשבע"]) ∧ (fifth p true false = !p)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (i o : Bool) :
    ((words.drop 6).take 6 = ["ממון", "המחייבתו", "כפל", "פוטרו", "מן", "החומש"] ∧
     (words.drop 19).take 6 = ["שבועה", "המחייבתו", "כפל", "פוטרתו", "מן", "החומש"]) ∧
    (fifth true i o = fifth false i o ↔ i = o) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases o <;> decide

end Talmud.DoubleOnOneOathAndFifthOnAnother
