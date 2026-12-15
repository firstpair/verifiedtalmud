import VerifiedTalmud.Catalog
/-! 82b:13–14. The first flag marks a burnt offering, the second a knife. Abraham took the knife for the offering that became a burnt offering. The first flag marks a male priest, the second an offering compared to a meal offering. Only male priests eat it. -/
namespace Talmud.KnifeOfAbrahamAndMalePriests
open Catalog

def paragraph13 : List String := ["אלא", "סכין", "ועולה", "גופה", "מנלן", "דכתיב", "(בראשית", "כב,", "י)", "וישלח", "אברהם", "את", "ידו", "ויקח", "את", "המאכלת", "לשחוט", "את", "בנו", "והתם", "עולה", "הוא", "דכתיב", "(בראשית", "כב,", "יג)", "ויעלהו", "לעולה", "תחת", "בנו"]
def paragraph14 : List String := ["מנחה", "מה", "מנחה", "אינה", "נאכלת", "אלא", "לזכרי", "כהונה", "אף", "כל", "אין", "נאכלין", "אלא", "לזכרי", "כהונה", "מאי", "אי", "חטאת", "ואשם"]

def words : List String := paragraph13 ++ paragraph14
abbrev validSlaughter (burntOffering knife : Bool) : Bool := !burntOffering || knife
abbrev mayEat (malePriest mealOffering : Bool) : Bool := malePriest || !mealOffering

def inPassage (p : Person) : Bool :=
  if p = «abraham» then decide ((words.drop 9).take 2 = ["וישלח", "אברהם"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «abraham» = true ∧
     (words.drop 13).take 6 = ["ויקח", "את", "המאכלת", "לשחוט", "את", "בנו"]) ∧
    (validSlaughter true k = k) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (m : Bool) :
    (inPassage «abraham» = true ∧
     (words.drop 31).take 7 = ["מה", "מנחה", "אינה", "נאכלת", "אלא", "לזכרי", "כהונה"]) ∧
    (mayEat m true = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.KnifeOfAbrahamAndMalePriests
