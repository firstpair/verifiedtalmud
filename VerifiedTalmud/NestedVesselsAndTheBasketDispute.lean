import VerifiedTalmud.Catalog
/-! 22a:8–9. Assume adequate immersion otherwise. The opening threshold matters when the outer vessel does not require immersion itself. Follow the alignment of Rava with the first ruling and Ila with the stricter position in the basket case. -/
namespace Talmud.NestedVesselsAndTheBasketDispute
open Catalog

def paragraph8 : List String := ["דתנן", "כלים", "שמילאן", "כלים", "והטבילן", "הרי", "אלו", "טהורין", "ואם", "לא", "טבל", "מים", "המעורבים", "עד", "שיהיו", "מעורבין", "כשפופרת", "הנוד", "מאי", "קאמר", "ואם", "לא", "טבל", "ה\"ק", "ואם", "אינו", "צריך", "להטבילו", "ומים", "המעורבין", "עד", "שיהו", "מעורבין", "כשפופרת", "הנוד"]
def paragraph9 : List String := ["והא", "דרבא", "ודר'", "אילא", "תנאי", "היא", "דתניא", "סל", "וגרגותני", "שמילאן", "כלים", "והטבילן", "בין", "לקודש", "בין", "לתרומה", "טהורין", "אבא", "שאול", "אומר", "לתרומה", "אבל", "לא", "לקודש"]

def words : List String := paragraph8 ++ paragraph9
abbrev voices := [«rava»,«rabbi-ila-jerusalem»,«abba-shaul»]
abbrev joined (needs wide : Bool) := needs || wide
abbrev basket (strict sacred : Bool) := !strict || !sacred

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 36).take 1 = ["דרבא"]) else
  if p = «rabbi-ila-jerusalem» then decide ((words.drop 37).take 2 = ["ודר'", "אילא"]) else
  if p = «abba-shaul» then decide ((words.drop 52).take 2 = ["אבא", "שאול"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «abba-shaul» = true ∧
     (words.drop 24).take 11 = ["ואם", "אינו", "צריך", "להטבילו", "ומים", "המעורבין", "עד", "שיהו", "מעורבין", "כשפופרת", "הנוד"]) ∧
    (joined n true ≠ joined n false ↔ n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (s : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «abba-shaul» = true ∧
     (words.drop 35).take 6 = ["והא", "דרבא", "ודר'", "אילא", "תנאי", "היא"] ∧
     (words.drop 47).take 5 = ["בין", "לקודש", "בין", "לתרומה", "טהורין"] ∧
     (words.drop 52).take 7 = ["אבא", "שאול", "אומר", "לתרומה", "אבל", "לא", "לקודש"]) ∧
    (voices.Nodup ∧ (basket true s ≠ basket false s ↔ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.NestedVesselsAndTheBasketDispute
