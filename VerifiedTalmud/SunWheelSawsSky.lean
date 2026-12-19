import VerifiedTalmud.Catalog
/-! 20b:10–11. Sun saws. Three. -/
namespace Talmud.SunWheelSawsSky
open Catalog

def paragraph10 : List String := ["דא\"ר", "לוי", "מפני", "מה", "אין", "קולו", "של", "אדם", "נשמע", "ביום", "כדרך", "שנשמע", "בלילה", "מפני", "גלגל", "חמה", "שמנסר", "ברקיע", "כחרש", "המנסר", "בארזים", "והאי", "חירגא", "דיומא", "לא", "שמיה", "והיינו", "דקאמר", "נבוכדנצר", "(דניאל", "ד,", "לב)", "וכל", "דיירי", "ארעא", "(כלא)", "חשיבין"]
def paragraph11 : List String := ["ת\"ר", "אלמלא", "גלגל", "חמה", "נשמע", "קול", "המונה", "של", "רומי", "ואלמלא", "קול", "המונה", "של", "רומי", "נשמע", "קול", "גלגל", "חמה", "ת\"ר", "שלש", "קולות", "הולכין", "מסוף", "העולם", "ועד", "סופו", "ואלו", "הן", "קול", "גלגל", "חמה", "וקול", "המונה", "של", "רומי", "וקול", "נשמה", "בשעה", "שיוצאה", "מן", "הגוף", "וי\"א", "אף", "לידה"]

def words : List String := paragraph10 ++ paragraph11
abbrev voices5123 : Nat := 3

def inPassage (p : Person) : Bool :=
  if p = «nebuchadnezzar» then decide ((words.drop 28).take 1 = ["נבוכדנצר"]) else
  false

theorem textualCase  :
    (inPassage «nebuchadnezzar» = true ∧
     (words.drop 13).take 5 = ["מפני", "גלגל", "חמה", "שמנסר", "ברקיע"]) ∧
    (voices5123 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «nebuchadnezzar» = true ∧
     (words.drop 56).take 7 = ["שלש", "קולות", "הולכין", "מסוף", "העולם", "ועד", "סופו"]) ∧
    (voices5123 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SunWheelSawsSky
