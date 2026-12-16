import VerifiedTalmud.Catalog
/-! 13a:4. Count each named part once, followed by the two comparisons concerning the throne. No absolute distance is inferred. The aligned explanation identifies the addressee as Nebuchadnezzar. The positive direction marks his proposed ascent and the negative direction the predicted descent. -/
namespace Talmud.TheAscentAndThePit
open Catalog

def words : List String := ["למעלה", "מהן", "חיות", "הקדש", "רגלי", "החיות", "כנגד", "כולם", "קרסולי", "החיות", "כנגד", "כולן", "שוקי", "החיות", "כנגד", "כולן", "רכובי", "החיות", "כנגד", "כולן", "ירכי", "החיות", "כנגד", "כולן", "גופי", "החיות", "כנגד", "כולן", "צוארי", "החיות", "כנגד", "כולן", "ראשי", "החיות", "כנגד", "כולן", "קרני", "החיות", "כנגד", "כולן", "למעלה", "מהן", "כסא", "כבוד", "רגלי", "כסא", "הכבוד", "כנגד", "כולן", "כסא", "הכבוד", "כנגד", "כולן", "מלך", "אל", "חי", "וקים", "רם", "ונשא", "שוכן", "עליהם", "ואתה", "אמרת", "אעלה", "על", "במתי", "עב", "אדמה", "לעליון", "אך", "אל", "שאול", "תורד", "אל", "ירכתי", "בור:"]

abbrev creatures576 := ["feet","ankles","shins","knees","thighs","bodies","necks","heads","horns"]
abbrev levels576 := creatures576 ++ ["throne feet","throne"]
abbrev direction576 (boast : Bool) : Int := if boast then 1 else -1

def inPassage (p : Person) : Bool :=
  if p = «nebuchadnezzar» then decide ((words.drop 61).take 2 = ["ואתה", "אמרת"]) else
  false

theorem textualCase  :
    (inPassage «nebuchadnezzar» = true ∧
     (words.drop 4).take 4 = ["רגלי", "החיות", "כנגד", "כולם"] ∧
     (words.drop 36).take 4 = ["קרני", "החיות", "כנגד", "כולן"] ∧
     (words.drop 45).take 4 = ["כסא", "הכבוד", "כנגד", "כולן"]) ∧
    (creatures576.length = 9 ∧ levels576.length = 11) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «nebuchadnezzar» = true ∧
     (words.drop 61).take 15 = ["ואתה", "אמרת", "אעלה", "על", "במתי", "עב", "אדמה", "לעליון", "אך", "אל", "שאול", "תורד", "אל", "ירכתי", "בור:"]) ∧
    (direction576 false < 0 ∧ direction576 true = -direction576 false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheAscentAndThePit
