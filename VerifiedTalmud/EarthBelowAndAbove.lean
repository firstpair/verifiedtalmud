import VerifiedTalmud.Catalog
/-! 31a:2. Count one layer beneath the blood and one above it. With one layer below, a total of two requires a layer above. -/
namespace Talmud.EarthBelowAndAbove
open Catalog

def words : List String := ["והא", "בעי", "כסוי", "וכי", "תימא", "דמכסו", "ליה", "והאמר", "רבי", "זירא", "אמר", "רב", "השוחט", "צריך", "שיתן", "עפר", "למטה", "ועפר", "למעלה", "שנאמר", "(ויקרא", "יז,", "יג)", "וכסהו", "בעפר", "עפר", "לא", "נאמר", "אלא", "בעפר", "מלמד", "שהשוחט", "צריך", "שיתן", "עפר", "למטה", "ועפר", "למעלה"]

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 9).take 1 = ["זירא"]) else
  if p = «rav» then decide ((words.drop 10).take 3 = ["אמר", "רב", "השוחט"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rav-zera» = true ∧
     inPassage «rav» = true ∧
     (words.drop 13).take 6 = ["צריך", "שיתן", "עפר", "למטה", "ועפר", "למעלה"]) ∧
    (b = 1 → a = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (l u : Nat) :
    (inPassage «rav-zera» = true ∧
     inPassage «rav» = true ∧
     (words.drop 25).take 5 = ["עפר", "לא", "נאמר", "אלא", "בעפר"]) ∧
    (l = 1 → 2 ≤ l + u → 1 ≤ u) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.EarthBelowAndAbove
