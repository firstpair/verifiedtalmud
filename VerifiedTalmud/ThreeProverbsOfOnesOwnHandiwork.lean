import VerifiedTalmud.Catalog
/-! 28a:3–5. Rav Yosef cites the carpenter’s spoon and Abaye the maker of stocks. In each saying the maker suffers through his own work. Rava uses the arrow maker. Each of the three sayings has a different speaker and a different image. -/
namespace Talmud.ThreeProverbsOfOnesOwnHandiwork
open Catalog

def paragraph3 : List String := ["אמר", "רב", "יוסף", "היינו", "דאמרי", "אינשי", "כפא", "דחטא", "נגרא", "בגווה", "נשרוף", "חרדלא"]
def paragraph4 : List String := ["(אמר", "אביי)", "סדנא", "בסדני", "יתיב", "מדויל", "ידיה", "משתלים"]
def paragraph5 : List String := ["רבא", "אמר", "גירא", "בגירי", "מקטיל", "מדויל", "ידיה", "משתלים:"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev sayings : List (Person × String) := [(«rav-yosef-b-chiyya»,"spoon"),(«abaye»,"stocks"),(«rava»,"arrows")]

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 1).take 2 = ["רב", "יוסף"]) else
  if p = «abaye» then decide ((words.drop 13).take 1 = ["אביי)"]) else
  if p = «rava» then decide ((words.drop 20).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 6).take 3 = ["כפא", "דחטא", "נגרא"] ∧
     (words.drop 14).take 3 = ["סדנא", "בסדני", "יתיב"]) ∧
    (sayings.take 2 = [(«rav-yosef-b-chiyya»,"spoon"),(«abaye»,"stocks")]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 20).take 5 = ["רבא", "אמר", "גירא", "בגירי", "מקטיל"] ∧
     (words.drop 25).take 3 = ["מדויל", "ידיה", "משתלים:"]) ∧
    (sayings.getLast? = some («rava»,"arrows") ∧ (sayings.map Prod.fst).Nodup ∧ (sayings.map Prod.snd).Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeProverbsOfOnesOwnHandiwork
