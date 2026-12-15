import VerifiedTalmud.Catalog
/-! 16a:10–11. Test transmission of an earlier intention to a later silent act. Reversal avoids such transmission but conflicts with the stated order. Model two independent agents. Only the same priest can continue his own intention into the silent act. -/
namespace Talmud.TwoPriestsAndSilentFrankincense
open Catalog

def paragraph10 : List String := ["אימא", "וכבר", "נתן", "את", "הלבונה", "בשתיקה", "מעיקרא", "שתי", "תשובות", "בדבר", "חדא", "דהיינו", "קמייתא", "ועוד", "התניא", "אח\"כ"]
def paragraph11 : List String := ["תרגמא", "רב", "חנינא", "בב'", "דיעות"]

def words : List String := paragraph10 ++ paragraph11
abbrev carry (samePriest handfulFirst : Bool) := samePriest && handfulFirst

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 17).take 2 = ["רב", "חנינא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 1).take 6 = ["וכבר", "נתן", "את", "הלבונה", "בשתיקה", "מעיקרא"] ∧
     (words.drop 13).take 3 = ["ועוד", "התניא", "אח\"כ"]) ∧
    (carry s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 16).take 5 = ["תרגמא", "רב", "חנינא", "בב'", "דיעות"]) ∧
    (carry s true = false ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TwoPriestsAndSilentFrankincense
