import VerifiedTalmud.Catalog
/-! 87a:2–3. Fix one date for all. Model the concern that signatures apply only to the last item when entries are unconnected. Apply the same linkage test to a greeting with a prefixed vav and to the connected series of names. Only this objection is tested. -/
namespace Talmud.TheConjunctionBeforeTheGreeting
open Catalog

def paragraph2 : List String := ["מתקיף", "לה", "רבי", "אבא", "לר'", "יוחנן", "דאמר", "זמן", "אחד", "לכולן", "זהו", "כלל", "ליחוש", "דלמא", "כי", "חתמו", "סהדי", "אבתרא", "הוא", "דחתימי", "מי", "לא", "תניא", "עדים", "חתומין", "על", "שאילת", "שלום", "בגט", "פסול", "חיישינן", "שמא", "על", "שאילת", "שלום", "חתמו"]
def paragraph3 : List String := ["לאו", "איתמר", "עלה", "א\"ר", "אבהו", "לדידי", "מפרשא", "לי", "מיניה", "דרבי", "יוחנן", "שאלו", "פסול", "ושאלו", "כשר", "ה\"נ", "דכתיב", "ביה", "פלוני", "ופלוני", "ופלוני"]

def words : List String := paragraph2 ++ paragraph3
abbrev onlyLastPossible (linked : Bool) := !linked
abbrev passes (linked : Bool) := !(onlyLastPossible linked)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 2).take 2 = ["רבי", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 4).take 2 = ["לר'", "יוחנן"]) else
  if p = «rabbi-abahu» then decide ((words.drop 40).take 1 = ["אבהו"]) else
  false

theorem textualCase (joined : Bool) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 0).take 4 = ["מתקיף", "לה", "רבי", "אבא"] ∧
     (words.drop 7).take 5 = ["זמן", "אחד", "לכולן", "זהו", "כלל"] ∧
     (words.drop 17).take 3 = ["אבתרא", "הוא", "דחתימי"]) ∧
    (onlyLastPossible joined = true ↔ joined = false) := by
  refine ⟨by decide, ?_⟩
  cases joined <;> decide

theorem consequence  :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 40).take 7 = ["אבהו", "לדידי", "מפרשא", "לי", "מיניה", "דרבי", "יוחנן"] ∧
     (words.drop 47).take 4 = ["שאלו", "פסול", "ושאלו", "כשר"] ∧
     (words.drop 54).take 3 = ["פלוני", "ופלוני", "ופלוני"]) ∧
    (passes false = false ∧ passes true = true ∧ onlyLastPossible true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheConjunctionBeforeTheGreeting
