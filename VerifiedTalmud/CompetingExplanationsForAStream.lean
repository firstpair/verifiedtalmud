import VerifiedTalmud.Catalog
/-! 50b:1–5. Compare thickness and stringiness as rival criteria. Their disagreement need not settle the question. Allow physical reunion as Zeira and Mar suggest. The final comparison also distinguishes the two grounds. Leave Ravina unnumbered. -/
namespace Talmud.CompetingExplanationsForAStream
open Catalog

def paragraph1 : List String := ["ב\"ש", "אומרים", "אף", "המקפה", "של", "גריסין", "ושל", "פול", "מפני", "שהיא", "סולדת", "לאחוריה"]
def paragraph2 : List String := ["בעי", "רמי", "בר", "חמא", "יש", "נצוק", "לאוכלין", "או", "אין", "נצוק", "לאוכלין", "מי", "אמרינן", "משום", "דאית", "בהו", "רירי", "והני", "לית", "בהו", "רירי", "או", "דלמא", "משום", "דסמיכין", "הוא", "והכא", "הא", "סמיכין"]
def paragraph3 : List String := ["אמר", "רבא", "ת\"ש", "חלב", "המת", "שהוא", "שלם", "והתיכו", "טמא", "היה", "מפורד", "והתיכו", "טהור", "ואי", "סלקא", "דעתך", "אין", "נצוק", "לאוכלין", "שלם", "והתיכו", "נמי", "ליטהר"]
def paragraph4 : List String := ["א\"ר", "זירא", "אנא", "ומר", "בריה", "דרבינא", "תרגימנא", "הכא", "במאי", "עסקינן", "כגון", "דבהדי", "דמרתח", "ליה", "סליק", "עמודא", "דנורא", "לפומיה", "דמנא", "וקרש", "דאיתיה", "כולא", "גבי", "הדדי"]
def paragraph5 : List String := ["א\"ל", "רבינא", "לרב", "אשי", "ת\"ש", "ב\"ש", "אומרים", "אף", "המקפה", "של", "גריסין", "ושל", "פול", "מפני", "שהן", "סולדין", "לאחוריהן", "מידי", "איריא", "התם", "משום", "דסמיכין", "הכא", "משום", "רירי:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev connects (byThickness thick stringy : Bool) := if byThickness then thick else stringy
abbrev continuous (stream joined : Bool) := stream || joined

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 13).take 3 = ["רמי", "בר", "חמא"]) else
  if p = «rava» then decide ((words.drop 42).take 1 = ["רבא"]) else
  if p = «rav-zera» then decide ((words.drop 64).take 2 = ["א\"ר", "זירא"]) else
  if p = «mar-b-ravina» then decide ((words.drop 67).take 3 = ["ומר", "בריה", "דרבינא"]) else
  if p = «rav-ashi» then decide ((words.drop 90).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase (t s : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «mar-b-ravina» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 12).take 11 = ["בעי", "רמי", "בר", "חמא", "יש", "נצוק", "לאוכלין", "או", "אין", "נצוק", "לאוכלין"] ∧
     (words.drop 23).take 6 = ["מי", "אמרינן", "משום", "דאית", "בהו", "רירי"] ∧
     (words.drop 33).take 5 = ["או", "דלמא", "משום", "דסמיכין", "הוא"]) ∧
    (connects true t s ≠ connects false t s ↔ t ≠ s) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «mar-b-ravina» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 41).take 9 = ["אמר", "רבא", "ת\"ש", "חלב", "המת", "שהוא", "שלם", "והתיכו", "טמא"] ∧
     (words.drop 64).take 7 = ["א\"ר", "זירא", "אנא", "ומר", "בריה", "דרבינא", "תרגימנא"] ∧
     (words.drop 83).take 5 = ["וקרש", "דאיתיה", "כולא", "גבי", "הדדי"] ∧
     (words.drop 105).take 8 = ["מידי", "איריא", "התם", "משום", "דסמיכין", "הכא", "משום", "רירי:"]) ∧
    (continuous s true = true ∧ connects true true false ≠ connects false true false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.CompetingExplanationsForAStream
