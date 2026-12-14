import VerifiedTalmud.Catalog
/-! 142a:18–19. A hundred measures of ordinary produce are shared between two fallen measures. Let n be the whole and e the part eaten from the other side, as in the teaching of Rabbi Shimon ben Elazar. -/
namespace Talmud.TerumaFallingTwice
open Catalog

def paragraph18 : List String := ["וממאי", "דילמא", "התם", "בהא", "קמיפלגי", "דתנא", "קמא", "סבר", "אע\"ג", "דנפלו", "בזה", "אחר", "זה", "כמאן", "דנפל", "בבת", "אחת", "דמי", "והא", "לחמשין", "נפלה", "והא", "לחמשין", "נפלה", "ור\"ש", "סבר", "קמייתא", "בטיל", "במאה", "והא", "תיבטיל", "במאה", "וחד"]
def paragraph19 : List String := ["אלא", "הוא", "דאמר", "כרבי", "שמעון", "בן", "אלעזר", "דתניא", "ר'", "שמעון", "בן", "אלעזר", "אומר", "נותן", "עיניו", "בצד", "זה", "ואוכל", "מצד", "אחר"]

def words : List String := paragraph18 ++ paragraph19


def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 37).take 3 = ["שמעון", "בן", "אלעזר"]) else
  false

theorem textualCase (t h : Nat) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 18).take 6 = ["והא", "לחמשין", "נפלה", "והא", "לחמשין", "נפלה"]) ∧
    (t = 100 → h * 2 = t → h = 50) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (e n : Nat) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 46).take 7 = ["נותן", "עיניו", "בצד", "זה", "ואוכל", "מצד", "אחר"]) ∧
    (e ≤ n → (n - e) + e = n) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TerumaFallingTwice
