import VerifiedTalmud.Catalog
/-! 80a:20–21. A true flag marks an undomesticated species, whose fat is permitted. Ravina in this paragraph is not linked because the catalog has more than one. Take forty as the nominal count for each of the two, as the mishna words it. -/
namespace Talmud.WildGoatFatAndLashes
open Catalog

def paragraph20 : List String := ["מתקיף", "לה", "רב", "אחא", "בריה", "דרב", "איקא", "ודלמא", "מינא", "דאקו", "נינהו", "אמר", "ליה", "רבינא", "לרב", "אשי", "ודלמא", "מינא", "דתאו", "או", "מינא", "דזמר", "נינהו", "א\"ל", "רב", "נחמן", "לרב", "אשי", "אמימר", "שרי", "תרבייהו:"]
def paragraph21 : List String := ["כיצד", "השוחט", "וכו':", "אמר", "רבי", "אושעיא", "כולה", "מתניתין", "דלא", "כר'", "שמעון", "ממאי", "מדקא", "תני", "קדשים", "בחוץ", "הראשון", "חייב", "כרת", "ושניהם", "פסולים", "ושניהם", "סופגים", "את", "הארבעים", "מכדי", "שמעינן", "ליה", "לרבי", "שמעון", "דאמר", "שחיטה", "שאינה", "ראויה", "לא", "שמה", "שחיטה"]

def words : List String := paragraph20 ++ paragraph21
abbrev fatPermitted (wild : Bool) := wild

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-rav-iqa» then decide ((words.drop 3).take 4 = ["אחא", "בריה", "דרב", "איקא"]) else
  if p = «rav-ashi» then decide ((words.drop 15).take 1 = ["אשי"]) else
  if p = «amemar» then decide ((words.drop 28).take 1 = ["אמימר"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 36).take 1 = ["אושעיא"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 41).take 1 = ["שמעון"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-aha-b-rav-iqa» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «amemar» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 28).take 3 = ["אמימר", "שרי", "תרבייהו:"]) ∧
    (fatPermitted w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (a b : Nat) :
    (inPassage «rav-aha-b-rav-iqa» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «amemar» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 52).take 4 = ["ושניהם", "סופגים", "את", "הארבעים"]) ∧
    (a = 40 → b = 40 → a + b = 80) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.WildGoatFatAndLashes
