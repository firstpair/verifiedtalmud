import VerifiedTalmud.Catalog
/-! 146a:10–11. The Gemara reads the ruling as speaking of gifts that did wear out, so the question stays open. Only trifles such as a veil and a hairnet. -/
namespace Talmud.GiftsMadeToWearOut
open Catalog

def paragraph10 : List String := ["בעי", "רבא", "סבלונות", "העשוין", "ליבלות", "ולא", "בלו", "מהו", "תא", "שמע", "וזו", "הלכה", "העלה", "רבי", "אחא", "שר", "הבירה", "לפני", "חכמים", "באושא", "ואמרו", "סבלונות", "העשוין", "ליבלות", "אין", "נגבין", "ושאין", "עשוין", "ליבלות", "נגבין", "מאי", "לאו", "אע\"ג", "דלא", "בלו", "לא", "דבלו"]
def paragraph11 : List String := ["תא", "שמע", "סבלונות", "מועטין", "שתשתמש", "בהן", "והיא", "בבית", "אביה", "אין", "נגבין", "תרגמה", "רבא", "בייבא", "וסבכתא"]

def words : List String := paragraph10 ++ paragraph11
abbrev collected (madeToWearOut wornOut : Bool) := !(madeToWearOut && wornOut)
abbrev fewCollected (trifle usedAtHerFathers : Bool) := !(trifle && usedAtHerFathers)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["בעי", "רבא"]) else
  if p = «rabbi-acha-sar-habirah» then decide ((words.drop 14).take 3 = ["אחא", "שר", "הבירה"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-acha-sar-habirah» = true ∧
     (words.drop 21).take 9 = ["סבלונות", "העשוין", "ליבלות", "אין", "נגבין", "ושאין", "עשוין", "ליבלות", "נגבין"]) ∧
    (collected false w = true ∧ collected true w = !w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (u : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-acha-sar-habirah» = true ∧
     (words.drop 48).take 4 = ["תרגמה", "רבא", "בייבא", "וסבכתא"]) ∧
    (fewCollected false u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.GiftsMadeToWearOut
